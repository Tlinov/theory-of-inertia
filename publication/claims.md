# Связь утверждений с доказательствами и исполнением

Нумерация относится к `manuscript.md`. Число деклараций всего Lean-проекта
включает вспомогательные леммы и контрпримеры; оно не является числом
доказанных физических законов.

1. **Сохранение и тело.** Общие перестановки и вложенное исполнение:
   `formal/PeriodicInertia/Hierarchy.lean`, `hierarchy_conserves`,
   `hierarchy_correct`. Конкретное восьмиконтактное слово:
   `RelationalBody.lean`, `intrinsic_return_closed`,
   `intrinsic_return_preserves_participants`; `physics/period_body.py`,
   тест всех восьми срезов с различимыми метками.
   Проверка Python не является доказательством всего Python-интерпретатора.
2. **Причинность.** `ReturnGeometry.lean`, `local_return_dependencies`,
   `local_return_wavefront`. В коде `send` требует соседства, сигналы хранят
   фактические пути. Предельная скорость в единицах любых физических часов
   отдельной теоремой не установлена.
3. **Свёртка.** `Dynamics.lean`, `Hierarchy.lean` и общие законы продолжения.
   Подробное и свёрнутое исполнения сверяют полное доступное состояние
   портов, участников и причинных чтений. Произвольные конфликтующие встречи
   не объявлены коммутирующими.
4. **Ранг.** `ReturnGeometry.lean`: `conserved_contact_unique_coordinates`,
   `conserved_contact_additive`; отдельно `contact_quotient_exact` и
   `contact_orthogonal_channels_not_integer_basis`. Дополнительное ограничение
   одного замкнутого пути: `closed_binary_path_balances_crossings`.
5. **Оболочки и сечения.** Полный комбинаторный вывод дан в рукописи.
   `ReturnFlux.lean` проверяет упрощение сумм знаковых классов;
   `return_geometry.py` независимо перечисляет достигнутые адреса.
   Формализация кардинальности произвольной конечной оболочки целиком
   в Lean здесь не заявлена.
6. **Поток.** `ReturnFlux.lean`: `route_crossings_telescope`,
   `outward_route_has_unit_flux`, `closed_route_has_zero_net_flux`,
   `port_flux_holding_identity`, `port_flux_remainder_bound`.
   Исполнение: `period_fabric.py`, все ветви возвращаются владельцам.
   Формула относится к среднему исходящему потоку через сечение.
7. **Инертность и работа.** `ReturnWork.lean`:
   `impulse_changes_phase_resolved_transport`, `two_half_return_gate_balance`,
   `paired_return_work_is_square_difference`, `counted_work_path_telescopes`,
   `relational_velocity_change`. В коде `work_experiment.py`,
   независимый буквальный подсчёт `two-half-work.maude`.
8. **Работа составного тела.** `CollectiveWork.lean`:
   `two_child_work_decomposition`, `relative_return_work_nonnegative`.
   Для любого числа детей в рукописи дано доказательство раскрытием квадратов.
   `collective_experiment.py` проверяет действительный захват, общий перенос,
   сохранение меток и показания через C.
9. **Ограничение энергетического отождествления.** `ReturnWork.lean`,
   `no_fixed_work_per_new_open_return` и `measure_exchange_work.py`.
   Контрпример отвергает фиксированную энергетическую цену участника
   при принятой работе переноса; он не отвергает возможность иной
   сохраняемой меры организации продолжений.
10. **Условная энергетическая конструкция.** `EnergyClosure.lean`:
    `counter_return_rectangle`, `two_word_work`, `closed_source_target_balance`,
    `retained_word_cannot_below_rest`, `small_recoil_inertial_estimate`,
    `low_recoil_work_error`, `return_clock_transport_budget`.
    Предпосылка: сохраняемый полный прямоугольник взаимных возвратов.
    Счёт источников, тел и излучения: `physics/energy_period.py`;
    реальная причинная передача и радарные чтения: `energy_network.py`;
    наблюдение работы по завершённым словам: `run_energy_returns.py`.
    `energy-rebinding.maude` исполняет независимое поштучное сопоставление.
    Численные результаты: `checks/evidence/energy-returns/results.json`.
    $E_0=m_0c^2$ выведено из этой конструкции и предела слабого отклика;
    Lean проверяет конечные целочисленные тождества, текст — переход к пределу.
    Связь с дальним 3D-притяжением и ковариантность произвольного наблюдателя
    в это утверждение не входят.
11. **Микроскопическая и пространственная энергетика.** `MicroscopicEnergy.lean`:
    `weave_handover_conserves`, `complete_owner_rows`,
    `closed_weave_preserves_rectangle` выводят сохранение произведения
    из сохранения меток и полных обходов. `binary_relay_actual_exchange`
    фиксирует ограничение вывода из одних контактных меток.
    `spatial_word_rest_identity` доказывает общее тождество для направленных
    слов; `unshared_port_returns_nonnegative` — знак вклада пары.
    `no_fixed_gravity_carrier_price` проверяет несовместимость постоянной
    цены участника в двух точных опытах с отдачей. Исполнение:
    `return_weave.py`, `spatial_energy.py`, `measure_spatial_energy_bridge.py`.
    Это уточнение механизма и условий энергетического сопряжения;
    общий закон гравитационной потенциальной энергии остаётся открытым.
12. **Точность составной эстафеты.** `ScaleClosure.lean`:
    `nested_return_same_rule`, `nested_return_inventory`,
    `scale_all_future_arrivals`, `scale_regrouping_future`,
    `full_tagged_return`, `full_tagged_returns_fold`. Предпосылки —
    последовательная эстафета и сохранение внутреннего слова формы.
    `continuation_core.py` исполняет реальные приходы и удержанные исходящие
    продолжения; `return_forms.py` сохраняет границы будущих встреч;
    `continuation_clocks.py` читает возвраты через действительных участников.
    Формальная теорема о деревьях эстафеты не охватывает весь протокол
    конкурентной перестройки графа. Его два и три периода, очереди,
    сохранение меток и независимые события проверяются исполнением.
    Подтверждённый протокол: `checks/evidence/scale-closure/results.json`.
    Пространственная размерность, притяжение и физическая энергия
    в этом новом ядре ещё не выведены.
13. **Действующий собственный возврат.** `ActiveReturns.lean`:
    `oriented_step_reversible`, `oriented_inventory_is_role_exchange`,
    `oriented_unique_ownership`, `recurrent_injective_returns_to_origin`,
    `owned_claims_restore_organization`, `foreign_return_cannot_resume`,
    `actual_return_selects_continuation`. Предпосылки — обратимые направленные
    продолжения и собственные, действительно восстановленные состояния.
    Исполнение: `active_returns.py`; свёртка: `active_return_forms.py`;
    причинное чтение: `active_return_clocks.py`. Вложенные AB и ABC,
    незавершённые фазы и два/три периода проверяются в `active_return_experiments.py`
    и `tests/test_active_returns.py`. Контроль другим исполнителем:
    `checks/models/oriented-return.maude`. Исходные отношения и владение
    отдельных периодов заданы; физическая энергия этим ядром не выведена.
14. **Составное владение из истории встреч.** `ReturnFormation.lean`:
    `confirmation_requires_owned_closure`, `unfinished_ownership_blocks_formation`,
    `different_owners_block_confirmation`, `different_return_word_blocks_confirmation`,
    `equal_consecutive_closed_returns_confirm`, `formation_preserves_inventory`,
    `formation_preserves_unique_constituents`, `confirmed_return_preserves_outward_future`.
    Исполнение: `return_formation.py`; исходная неразмеченная сеть и численные
    контроли: `return_formation_experiment.py`, `tests/test_return_formation.py`.
    Правило совпадения проверяется также `return-formation.maude`.
    AB и ABC отсутствуют во входе и получают собственные продолжения после
    исполненных подтверждений. Начальная сеть и правило удержания внешнего
    выхода до двух совпавших возвратов остаются условиями конструкции.

Независимые Maude-модели сверяют отдельные переходы другим исполнителем.
Они не являются внешним предметным рецензированием. Подготовленный пакет
не имеет статуса рецензированной публикации.
