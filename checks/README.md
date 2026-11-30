# Проверки Теории времени

**Автор:** Тлинов Амир Муратович / Amir Tlinov ([ORCID: 0009-0009-0745-9141](https://orcid.org/0009-0009-0745-9141))

Этот стенд сопровождает [основной документ](../theory.md). Математические доказательства находятся в его разделе 2; Maude вычисляет выбранные примеры и контрпримеры. Протоколы Qwen сохранены как результаты прежних запусков.

## Самостоятельные примеры

Из корня папки:

```sh
python3 checks/run.py
```

Требуются Python 3 и `calc` с настроенным Maude. Скрипт ищет `calc` в `PATH`, затем в `~/.local/bin/calc`. Для другого пути можно задать `CALC_BIN`. Все арифметические операции и преобразования состояния выполняются в [models/core.maude](models/core.maude). Python запускает CLI и проверяет возвращённые термы.

Проверены 17 конкретных запросов: фаза с ненулевым началом, эстафета и её инвариант, точная свёртка выбранного цикла, разбиение на границе воздействия, контрпример по скрытому состоянию, фазовые встречи, классическая передача энергии, десятичный масштаб и число пар.

| Case group | Cases | Expected behavior |
| --- | ---: | --- |
| Clock | 1 | `clock(3, 0)` |
| Relay | 2 | shifted body; conserved count |
| Folding and impact | 4 | exact fold; impact cannot be skipped |
| Hidden state | 2 | same observation; different continuation |
| Meetings | 3 | `1147`, `1146`, `absent` |
| Impulse energy | 3 | `3/2`, `1/2`, `-1/2` |
| Scale and cardinality | 2 | `1`, `256` |

Для двух контрпримеров правильный ответ — `false`; успешный тест проверяет именно этот ответ. Пример миллиарда шагов вычисляет компактную формулу, без миллиардного подробного контрольного прохода.

[evidence/calc-results.json](evidence/calc-results.json) содержит время, SHA-256 модели, входы, ожидаемые и фактические ответы, результат CLI и ссылки на его записи. Каталог `.calc/` хранит собственные receipts инструмента. Запросы в `experiments/` можно запускать по одному:

```sh
calc --workspace checks run experiments/crt-one-phase.json --brief
```

Повторный `run.py` обновляет `calc-results.json` и добавляет новые записи CLI. Если меняются определения модели или сами опыты, их результат относится уже к новой проверке; прежний документ не получает автоматически новый статус.

## Проверенный контактный код

Успешный прогон относится к коммиту `4ac33947fb093733eb42c2aa62dbcefc50c4d23a` проекта `Periodic_memory`. Наборы `contact` и `native_core` дали соответственно 7 и 17 успешных тестов. Это целевые проверки контактного механизма, а не полный выпуск проекта.

Сохранены:

- [native-committed-source.tar.gz](evidence/native-committed-source.tar.gz) — исходники, тесты, примеры, `Cargo.toml` и `Cargo.lock` проверенного коммита;
- [native-committed-source.json](evidence/native-committed-source.json) — идентичность коммита и SHA-256 архива;
- [native-committed-tests.json](evidence/native-committed-tests.json) — команда и результат;
- [native-committed-tests.log](evidence/native-committed-tests.log) — полный вывод.

Для повторения из корня этой папки:

```sh
source_dir=$(mktemp -d /tmp/periodic-inertia.XXXXXX)
tar -xzf checks/evidence/native-committed-source.tar.gz -C "$source_dir"
cargo test --manifest-path "$source_dir/Cargo.toml" --offline --locked --test contact --test native_core
```

Нужны Rust с поддержкой edition 2024 и зависимости из `Cargo.lock` в локальном кэше. При пустом кэше сначала загрузите зависимости через `cargo fetch --manifest-path "$source_dir/Cargo.toml" --locked`, затем выполните указанную команду. В измеренном запуске зависимости уже были доступны.

## Текущее внешнее ядро

`python3 checks/verify_external_contact_sources.py` проверяет текущие
`Periodic_memory` и `circle` без изменения их исходников. Запуск 2 ноября
2026 года дал 24 успешных теста `contact`/`native_core` и 34 теста `circle`.
[Протокол native](evidence/native-current-tests.json) и
[протокол circle](evidence/circle-current-tests.json) содержат HEAD, состояние
рабочего дерева и хеши исходников до и после исполнения. Хеши совпали.
Ошибки `owner` и видимости из старого архива в текущем дереве не повторились.

## Незакоммиченный рабочий снимок

[native-source.tar.gz](evidence/native-source.tar.gz) содержит отдельный снимок изменённых рабочих исходников. В [native-source.json](evidence/native-source.json) записаны исходный HEAD, время захвата, контрольные суммы каждого файла и архива. Этот снимок не прошёл компиляцию; [native-tests.log](evidence/native-tests.log) сохраняет шесть сообщений компилятора:

- недостаточная видимость `Waiting`, `prune_group_waits` и `validate_group_waits`;
- повторное определение метода `owner`;
- отсутствие `Serialize` для использованного кортежа состояния.

Это не результат выполнения тестов: до них сборка не дошла. Снимок мог захватить промежуточное состояние параллельной разработки. Вывод относится к сохранённым байтам; текущая рабочая папка соседнего проекта могла измениться после захвата.

Для воспроизведения этого исхода используйте тот же порядок распаковки с архивом `native-source.tar.gz`. Чужие незакоммиченные изменения не исправлялись в рамках подготовки документа.

## Сохранённые измерения Qwen

[qwen-sources.json](evidence/qwen-sources.json) хранит происхождение и SHA-256 трёх копий:

| Local copy | Original results file | Scope |
| --- | --- | --- |
| `qwen-storage.json` | `qwen.json` | exact weight reconstruction |
| `qwen-plan.json` | `nested-plan-compact.json` | retained execution plan |
| `qwen-quality.json` | `release-quality.json` | fixed numerical reference suite |

Исходный каталог: `/Users/amir/Desktop/Qwen2.5-0.5B/periodic_weights/results`. Полный связанный `artifacts/nested-plan-compact-model/report.json` на момент чтения совпал с SHA-256, записанным в протоколе плана. Остальные записи рассматриваются как сохранённые измерения; модель заново не запускалась.

Байты файлов, память плана, пиковая память процесса, количество арифметических действий и время генерации — разные показатели. Каждый используется только в пределах собственного протокола. Совпадение с f64 и совпадение с BF16 приведены раздельно.
