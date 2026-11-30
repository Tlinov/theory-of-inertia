"""Exact size of a plain Huffman code over the same BF16 values."""
import heapq
import json
import struct

import numpy as np

path = "/Users/amir/Desktop/Qwen2.5-0.5B/Qwen2.5-0.5B/model.safetensors"
with open(path, "rb") as f:
    n = struct.unpack("<Q", f.read(8))[0]
    header = json.loads(f.read(n))
    base = 8 + n
data = np.memmap(path, dtype=np.uint8, mode="r")
meta = {k: v for k, v in header.items() if k != "__metadata__"}
total = np.zeros(65536, dtype=np.int64)
for v in meta.values():
    s, e = v["data_offsets"]
    total += np.bincount(np.frombuffer(data[base + s:base + e], dtype=np.uint16), minlength=65536)
heap = [int(c) for c in total[total > 0]]
symbols = len(heap)
heapq.heapify(heap)
bits = 0
while len(heap) > 1:
    a, b = heapq.heappop(heap), heapq.heappop(heap)
    bits += a + b
    heapq.heappush(heap, a + b)
table = symbols * 3  # 16-bit value plus one byte of code length
print(json.dumps(dict(symbols=symbols, huffman_payload_bytes=bits // 8, table_bytes=table,
                      huffman_total_bytes=bits // 8 + table, project_artifact_bytes=677150012,
                      elements=int(total.sum()), huffman_bits_per_weight=round(bits / int(total.sum()), 4))))
