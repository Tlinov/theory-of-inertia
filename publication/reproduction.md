# Воспроизведение

Все команды выполняются из корня распакованного проекта. Исследовательское
ядро активных возвратов использует стандартную библиотеку Python.
Условный физический стенд дополнительно использует C-компилятор для FIFO.
Формальные доказательства закреплены на Lean 4.35.0.
Время запуска программ не является переменной моделируемого мира.

```sh
python3 verify_scale_closure.py
python3 verify_contact_gravity.py
python3 verify_energy_returns.py
python3 checks/measure_energy_clock_resolution.py
python3 checks/measure_spatial_energy_bridge.py
python3 checks/measure_exchange_work.py
```

Первые две команды проверяют Lean, отсутствие незавершённых доказательств,
регрессии, отдельные модели Maude и соответствующий сквозной опыт. Нужны `lake`
из закреплённого Lean toolchain и CLI `calc` с Maude. `calc` — отдельный
инструмент проекта; без него можно выполнить следующие доступные уровни:

```sh
python3 -m physics.run_scale_closure
python3 -m physics.run_contact_gravity
python3 -m physics.run_energy_returns
python3 -m unittest discover -s tests
cd formal
lake build
lake env lean -DwarningAsError=true Audit.lean
```

Этот сокращённый путь не считается новым выполнением Maude-проверок.
При повторном полном запуске `--reuse-execution` разрешает использовать
исполнительный протокол только при совпадении всех его хешей исходников.

Длинные причинные измерения:

```sh
python3 checks/measure_source_pressure.py --separation 2 --window 65536 --prepare 16384 --carriers 65536 --output checks/evidence/periodic-executor/pressure-R2-65536.json
python3 checks/measure_source_pressure.py --separation 4 --window 65536 --prepare 16384 --carriers 65536 --output checks/evidence/periodic-executor/pressure-R4-65536.json
python3 checks/measure_source_pressure.py --separation 6 --window 65536 --prepare 16384 --carriers 65536 --output checks/evidence/periodic-executor/pressure-R6-65536.json
python3 checks/measure_closed_pressure.py
python3 checks/analyze_return_pressure.py
python3 checks/measure_moving_work.py --phase 0 --output checks/evidence/periodic-executor/moving-work.json
python3 checks/measure_moving_work.py --phase 2 --output checks/evidence/periodic-executor/moving-work-quarter.json
python3 checks/measure_moving_work.py --phase 4 --output checks/evidence/periodic-executor/moving-work-opposite.json
python3 checks/compare_period_observers.py
```

Дальний контроль включает более миллиарда разрешённых местных возвратов
на каждый вариант. Это существенное вычисление; быстрый основной опыт
проверяет тот же механизм на меньшем ансамбле. Для полного разветвлённого
контроля с радиусом 24 требуется порядка 2 ГБ свободной памяти.

Сравнительные модели используют отдельное окружение:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r physics/requirements.txt
.venv/bin/python verify_returns.py
.venv/bin/python verify_geometry.py
.venv/bin/python verify_coupled.py
.venv/bin/python verify_bridges.py
.venv/bin/python verify_physics.py
.venv/bin/python verify_continuum_gravity.py
```

Их непрерывные интеграторы и полевые операторы не импортируются основным
периодическим механизмом. Проверка происхождения в этих моделях охватывает
все исходники физического каталога, поэтому изменение любого из них требует
нового сравнительного протокола.

Вычислительная часть:

```sh
cd experiments/sat-continuations
python3 verify.py
python3 verify_circuits.py
python3 throat_benchmark.py
```

Сохранённые SAT-протоколы могут использоваться повторно, если исходники
и все контрольные зависимости остались теми же. Публикационная проверка
проверяет это условие. Она не выдаёт старый запуск за новый.

## Артефакты и проверка происхождения

`checks/evidence/scale-closure/results.json` содержит составные эстафеты,
сохранение участников, вмешательство на внутренней границе, собственные
возвраты двух и трёх периодов и все пути доставленных меток/ответов C.
Исходные отношения заданы явно. В этом ядре ещё нет вывода физической
энергии или пространственной размерности. Обоснование: `scale-closure.md`.
Раздел `active_returns` содержит действующие целые AB/ABC, влияние стороны
на маршрут, незавершённые внутренние фазы, собственные возвраты как условия
выхода и точное сравнение подробного и свёрнутого причинного протокола.
`formal.active_theorems` закрепляет соответствующие 18 деклараций Lean.
Отдельные проверки: `python3 -m unittest discover -s tests -p test_active_returns.py`.
Раздел `active_returns.formation` теперь содержит образование AB и ABC
из общей сети без заданных составных пар: два подтверждающих возврата,
перенос владения, сохранённый внешний выход, полный подробный/свёрнутый
след и контроль смены соседа. Длины 12 и 18 измерены по контактам.
`formal.formation_theorems` закрепляет 14 деклараций этого правила.
Отдельные проверки: `python3 -m unittest discover -s tests -p test_return_formation.py`.

`checks/evidence/periodic-executor/results.json` содержит 41 условие
основного опыта, подробные причинные чтения, переносы, встречи, свёртку,
поток и работу. `formal-results.json` хранит проверенные декларации и их
зависимости. Файлы `pressure-R*-65536.json` относятся к закреплённой паре;
`moving-work*.json` — к свободно движущимся телам. `closed-pressure.json`
содержит отдельный контроль полностью вернувшихся ветвей. `exchange-work.json`
фиксирует ограничение энергетического отождествления.

`checks/evidence/energy-returns/results.json` содержит 24 условия
дополнительной энергетической конструкции: баланс конечных источников,
тел и исходящих единиц, работу по действительно пройденным словам,
торможение, серию инертных откликов и радарные часы в одном прогоне.
Его `scope` сохраняет условия вывода. Подробная механика и математический
вывод находятся в `energy-returns.md`. `verify_energy_returns.py`
проверяет Lean, все модульные тесты, отдельную Maude-перепривязку и этот опыт.
Опция `--reuse-formal` допускает использование только успешного формального
протокола с совпадающими хешами всех его входов.

`spatial-bridge.json` содержит трассу 144 последовательных передач связей,
кинематические пространственные слова и два точных контроля совместимости
энергетического баланса в 3D-исполнителе. Его успешный статус означает
воспроизведение заявленных результатов и контрпримеров. Флаги `scope`
отдельно фиксируют, что вывод из одних четырёх меток и гравитационная
потенциальная энергия не завершены. Обоснование: `microscopic-energy.md`.

```sh
python3 publication/verify.py
python3 publication/build.py
python3 publication/verify_bundle.py
```

Первая команда проверяет исходные и итоговые хеши, статусы всех включённых
протоколов и соответствие чисел рукописи. Вторая создаёт PDF, HTML и архив
с исходниками и теми же протоколами. PDF требует Pandoc, XeLaTeX и шрифты
PT Serif, PT Sans, PT Mono. HTML можно читать без этих шрифтов. Исходный
Markdown остаётся редактируемым. Никакая команда не публикует материалы
во внешнем сервисе.

Графики строятся из сохранённых измерений через Matplotlib. Сборка использует
`.venv/bin/python`, если это окружение уже создано указанными выше командами;
в противном случае Matplotlib должен быть доступен выбранному Python.

`publication/verification.json` фиксирует результат проверки и хеши входов.
Архив содержит `SHA256SUMS` для всех включённых файлов. Содержимое `.lake`,
`.venv`, `.native`, `.calc`, личные архивы переписки и исходные журналы
инструментов в него не входят. Машинные бинарники пересобираются локально.

`verify_bundle.py` (Python 3.12+) распаковывает конкретные байты архива,
сверяет все файлы, заново собирает Lean и C-модуль и повторяет опыт
составных продолжений, условный физический стенд и энергетическую
конструкцию. Сравнивается весь результат, а не только итоговые флаги. После этого
контрольная правка в изолированной копии должна быть отвергнута проверкой
происхождения. Временный каталог удаляется; результат сохраняется в
`unpacked-verification.json` с хешем проверенного архива.

Полного независимого предметного рецензирования пока не было. Проверка
в чисто распакованном каталоге подтверждает целостность пакета и возможность
запуска; она не меняет этот статус.
