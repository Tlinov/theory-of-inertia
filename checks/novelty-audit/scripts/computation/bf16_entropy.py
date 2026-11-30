"""What is the project's 'relative period' weight compression worth?

Read-only over model.safetensors. Baseline: the Shannon limit of a plain symbol
code over BF16 values, whole-file and per tensor (sum of each tensor's own
order-0 entropy, without counting its dictionary).
"""
import json
import struct
import numpy as np

path = "/Users/amir/Desktop/Qwen2.5-0.5B/Qwen2.5-0.5B/model.safetensors"
with open(path, "rb") as f:
    n = struct.unpack("<Q", f.read(8))[0]
    header = json.loads(f.read(n))
    base = 8 + n
meta = {k: v for k, v in header.items() if k != "__metadata__"}
data = np.memmap(path, dtype=np.uint8, mode="r")
dtypes = {v["dtype"] for v in meta.values()}
total = np.zeros(65536, dtype=np.int64)
per_tensor_bits = 0.0
per_tensor_dict_symbols = 0
elements = 0
for name, v in meta.items():
    start, end = v["data_offsets"]
    arr = np.frombuffer(data[base + start:base + end], dtype=np.uint16)
    counts = np.bincount(arr, minlength=65536)
    total += counts
    nz = counts[counts > 0]
    per_tensor_bits += float(-(nz * np.log2(nz / nz.sum())).sum())
    per_tensor_dict_symbols += len(nz)
    elements += arr.size
nz = total[total > 0]
h = float(-(nz / nz.sum() * np.log2(nz / nz.sum())).sum())
report = dict(
    dtypes=sorted(dtypes),
    tensors=len(meta),
    elements=elements,
    source_bytes=elements * 2,
    unique_bf16_values=int(len(nz)),
    order0_entropy_bits_per_weight=round(h, 4),
    order0_limit_bytes=int(h * elements / 8),
    per_tensor_order0_bytes_without_dictionaries=int(per_tensor_bits / 8),
    per_tensor_dictionary_symbols=per_tensor_dict_symbols,
    project_artifact_bytes=677150012,
    project_bits_per_weight=round(677150012 * 8 / elements, 4),
)
report["project_vs_global_order0"] = round(report["project_artifact_bytes"] / report["order0_limit_bytes"], 4)
report["project_vs_per_tensor_order0"] = round(report["project_artifact_bytes"] / report["per_tensor_order0_bytes_without_dictionaries"], 4)
print(json.dumps(report, indent=1))
