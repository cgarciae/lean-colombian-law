import CoLaw.Basic
import CoLaw.Mutation
import CoLaw.JornadaLey2101
import CoLaw.PrestacionesCst
import CoLaw.SeguridadSocial
import CoLaw.EstatutoTributario
import CoLaw.ConstitucionAuditoria
import CoLaw.ReformaPensional2381
import CoLaw.ReformaLaboral2466
import CoLaw.ProcesalCpacaCgp
import CoLaw.JurisprudenciaConstitucional
import CoLaw.ParchesVerificados
import CoLaw.BillLinter

/-!
# Audit.lean — Automated Axiom Audit for All Formal Lean 4 Proof Modules

Prints the exact axioms underlying headline theorems across all 9 formal modules.
`tools/audit.sh` runs `lake env lean Audit.lean` and fails if any axiom outside Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) appears.
-/

-- 1. Core Level-1 structural soundness & completeness meta-theorems
#print axioms CoLaw.resolved_of_not_misplaced
#print axioms CoLaw.all_refs_resolved_of_nil
#print axioms CoLaw.absent_of_scanDups
#print axioms CoLaw.duplicates_complete
#print axioms CoLaw.keys_unique_of_scanDups_nil
#print axioms CoLaw.isDuplicate_sound

-- 2. Negative / mutation test suite
#print axioms CoLaw.Mutation.baseline_is_clean
#print axioms CoLaw.Mutation.mutation_deleted_article_caught
#print axioms CoLaw.Mutation.mutation_repealed_article_caught
#print axioms CoLaw.Mutation.mutation_repealed_numeral_caught
#print axioms CoLaw.Mutation.mutation_missing_numeral_caught
#print axioms CoLaw.Mutation.mutation_duplicate_key_caught
#print axioms CoLaw.Mutation.mutation_corrupted_trie_rejected

-- 3. Ley 2101 de 2021 & CST Art. 161 (Workweek reduction 48h -> 42h)
#print axioms CoLaw.JornadaLey2101.weekly_hours_monotone
#print axioms CoLaw.JornadaLey2101.transition_convergence_2026
#print axioms CoLaw.JornadaLey2101.total_reduction_six_hours
#print axioms CoLaw.JornadaLey2101.wage_preservation_hourly_appreciation
#print axioms CoLaw.JornadaLey2101.ley2101_art6_large_employer_plateau
#print axioms CoLaw.JornadaLey2101.flexible_42h_feasible_5_and_6_days
#print axioms CoLaw.JornadaLey2101.five_days_at_8h_cannot_reach_42h

-- 4. CST Art. 64 severance cliff & Auxilio de Transporte cliff
#print axioms CoLaw.PrestacionesCst.auxilio_transporte_cliff
#print axioms CoLaw.PrestacionesCst.auxilio_transporte_dead_zone
#print axioms CoLaw.PrestacionesCst.auxilio_cliff_2025_benchmark
#print axioms CoLaw.PrestacionesCst.art64_year1_cliff_universal
#print axioms CoLaw.PrestacionesCst.art64_year1_dead_zone
#print axioms CoLaw.PrestacionesCst.art64_multiyear_cliff_universal

-- 5. Ley 100 / Ley 797 Fondo de Solidaridad Pensional (6 whole-base cliffs) & Salario Integral
#print axioms CoLaw.SeguridadSocial.fsp_six_cliffs_universal
#print axioms CoLaw.SeguridadSocial.fsp_4smmlv_dead_zone
#print axioms CoLaw.SeguridadSocial.salario_integral_ibc_cap_threshold

-- 6. Estatuto Tributario Art. 241 UVT micro-cliff & Art. 336 (Ley 2277) cap crossover
#print axioms CoLaw.EstatutoTributario.tax_always_below_income
#print axioms CoLaw.EstatutoTributario.art241_1700_uvt_micro_cliff
#print axioms CoLaw.EstatutoTributario.art241_1700_uvt_dead_zone
#print axioms CoLaw.EstatutoTributario.art241_taxpayer_favorable_dips
#print axioms CoLaw.EstatutoTributario.art336_cap_crossover_3350

-- 7. Constitución Política de Colombia (1991) structural & quorum audit
#print axioms CoLaw.ConstitucionAuditoria.constitucion_keys_pairwise_unique
#print axioms CoLaw.ConstitucionAuditoria.constitucion_coverage
#print axioms CoLaw.ConstitucionAuditoria.decisive_implies_deliberative
#print axioms CoLaw.ConstitucionAuditoria.absolute_implies_simple
#print axioms CoLaw.ConstitucionAuditoria.two_thirds_implies_absolute
#print axioms CoLaw.ConstitucionAuditoria.acto_legislativo_senate_108_escalation
#print axioms CoLaw.ConstitucionAuditoria.simple_majority_strictly_exceeds_quarter

-- 8. Ley 2381 de 2024 (Reforma Pensional: 2.3 SMMLV pillar, 5 FSP cliffs, women's weeks)
#print axioms CoLaw.ReformaPensional2381.pillar_conservation
#print axioms CoLaw.ReformaPensional2381.accai_activates_above_2_3_smmlv
#print axioms CoLaw.ReformaPensional2381.art20_contribution_split
#print axioms CoLaw.ReformaPensional2381.fsp2381_five_cliffs_universal
#print axioms CoLaw.ReformaPensional2381.fsp2381_11smmlv_massive_drop
#print axioms CoLaw.ReformaPensional2381.women_weeks_monotone
#print axioms CoLaw.ReformaPensional2381.women_weeks_convergence_2036

-- 9. Ley 2466 de 2025 (Reforma Laboral: CST Art. 160 night shift & Art. 179 Sunday surcharge)
#print axioms CoLaw.ReformaLaboral2466.art160_night_window_expansion
#print axioms CoLaw.ReformaLaboral2466.art160_reclassified_hours
#print axioms CoLaw.ReformaLaboral2466.evening_shift_night_hours_triple
#print axioms CoLaw.ReformaLaboral2466.sunday_surcharge_monotone
#print axioms CoLaw.ReformaLaboral2466.sunday_surcharge_convergence_2027
#print axioms CoLaw.ReformaLaboral2466.compounded_ley2101_ley2466_sunday_cost
#print axioms CoLaw.ReformaLaboral2466.compounded_sunday_night_cost

-- 10. CGP Art. 25/321 Quantía & Appealability Cliff, Ley 1755 Petitions & CPACA Caducidad
#print axioms CoLaw.ProcesalCpacaCgp.cuantia_exact_partition
#print axioms CoLaw.ProcesalCpacaCgp.cgp_appealability_cliff
#print axioms CoLaw.ProcesalCpacaCgp.appealability_monotone
#print axioms CoLaw.ProcesalCpacaCgp.petition_deadline_hierarchy
#print axioms CoLaw.ProcesalCpacaCgp.cpaca_timeline_ordering

-- 11. Corte Constitucional Jurisprudence Divergences (Level 3.5: C-197/2023, Art. 36, Art. 75)
#print axioms CoLaw.JurisprudenciaConstitucional.c197_2023_divergence_300_weeks
#print axioms CoLaw.JurisprudenciaConstitucional.art36_child_credit_floor
#print axioms CoLaw.JurisprudenciaConstitucional.max_women_reduction_450_weeks
#print axioms CoLaw.JurisprudenciaConstitucional.art75_transition_gender_band
#print axioms CoLaw.JurisprudenciaConstitucional.art75_one_week_cliffs

-- 12. Formally verified Before/After legislative patches
#print axioms CoLaw.ParchesVerificados.auxilio_patch_eliminates_cliff
#print axioms CoLaw.ParchesVerificados.fsp_marginal_eliminates_all_six_cliffs
#print axioms CoLaw.ParchesVerificados.fsp2381_marginal_eliminates_all_five_cliffs
#print axioms CoLaw.ParchesVerificados.art241_patch_tax_monotone
#print axioms CoLaw.ParchesVerificados.art241_patch_no_jump_error
#print axioms CoLaw.ParchesVerificados.art64_patch_eliminates_cliff

-- 13. Pre-publication legislative bill linter
#print axioms CoLaw.BillLinter.lintBill_empty_id
#print axioms CoLaw.BillLinter.replay_et_art191_207_2_breakage
#print axioms CoLaw.BillLinter.replay_ley142_cco457_breakage
