# Воспроизведение

Нужны Python 3.10 или новее, C-компилятор, Lean/Lake версии из
`formal/lean-toolchain` и CLI `calc` с Maude для независимых модельных проб.
Новый исполнитель не требует NumPy, SciPy или SymPy.
Для всех прежних непрерывных сравнений нужны зависимости из
`physics/requirements.txt`; их запускают в отдельном Python-окружении.

Из корня распакованного архива:

```sh
python3 verify_incidence_returns.py
```

Численный опыт отдельно:

```sh
python3 -m physics.run_incidence
```

Полный контур сохранённых сравнений:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r physics/requirements.txt
.venv/bin/python checks/verify_incidence_regressions.py
```

Стандартные инструменты позволяют повторить основные части и без обёртки
`calc`:

```sh
cd formal
lake build
lake env lean -DwarningAsError=true Audit.lean
cd ..
python3 -m unittest discover -s tests
python3 -m physics.run_incidence
```

Для обычного Maude загрузить `checks/models/incidence-cut.maude` и выполнить
`rewrite state(a,b,ready) .`. Получается `state(a,b,closed)` через пять
корневых правил. Отдельные состояния и правила доступны прямо в модели.

`checks/evidence/incidence-returns/experiment.json` содержит численные
результаты, явно незавершённые физические утверждения и хэш полной трассы.
Трасса — обычный JSON, сжатый gzip. `results.json` связывает данные с
исходниками и формальными доказательствами. Успешный статус проверки
механизма не означает завершённости фундаментальной физической программы:
это отдельно отражено полем `requested_program_complete`.

Архив не содержит установленных инструментов или готовых бинарников.
`publication/return-orbits/reproduce.py` проверяет хэши архива, собирает
исполнитель заново и сравнивает полный результат с вложенной трассой.
