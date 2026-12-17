import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ConstantCoefficientExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_le_of_close {x y : F} (h : ‖x - y‖ < ‖x‖) : ‖x‖ ≤ ‖y‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at this
  rcases le_max_iff.mp this with h1 | h1
  · linarith
  · exact h1

lemma isOrthogonal_of_close {r : ℕ} (w : Fin r → F) (hw : ∀ b, ‖w b‖ ≤ 1) (D : Set F)
    (hD : ∀ c : Fin r → F, (∀ b, c b ∈ D) → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * w b‖) (S : Set F)
    {c : Fin r → F} (hc : ∀ b, c b ∈ S)
    (happ : ∀ x ∈ S, ∀ (ε : ℝ), 0 < ε → ∃ d ∈ D, ‖x - d‖ < ε) (s : Fin r) :
    ‖c s‖ ≤ ‖∑ b, c b * w b‖ := by
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < ‖c s‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  choose d hdD hd using fun b => happ (c b) (hc b) (‖c s‖ / 2) (by positivity)
  have h1 : ‖c s‖ ≤ ‖d s‖ := norm_le_of_close (by linarith [hd s])
  have h2 : ‖∑ b, (d b - c b) * w b‖ ≤ ‖c s‖ / 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => ?_
    rw [norm_mul, norm_sub_rev]
    calc ‖c b - d b‖ * ‖w b‖ ≤ ‖c b - d b‖ * 1 := by gcongr; exact hw b
      _ ≤ ‖c s‖ / 2 := by rw [mul_one]; exact (hd b).le
  have h3 : ‖∑ b, d b * w b‖ < ‖c s‖ := by
    have e : ∑ b, d b * w b = ∑ b, c b * w b + ∑ b, (d b - c b) * w b := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt ?_)
    linarith
  have := hD d hdD s
  linarith
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)

def idExtension (hbig : LargeAction k P) : AffineSemistableModels.FieldExtensionData k P :=
  { Q := P, big := hbig, i := AlgHom.id k P, iso := fun _ => rfl }

lemma map_id_extension (hbig : LargeAction k P) {σ : Type} (g : MvPowerSeries σ P) :
    map ((idExtension hbig).i : P →+* (idExtension hbig).Q) g = g := by
  ext I; rfl

lemma sum_evalHomZero_translation {r : ℕ} (f : Fin r → G'.O) (y : Fin r → T.KK) :
    ‖∑ b, initialChartMap T G G' (f b) * thetaSeries T G (y b)‖ =
      supNorm (∑ b, subst T.st (f b : series j P) * T.taylorExpansion (y b)) := by
  have hb : ∀ b, IsBounded (subst T.st (f b : series j P) * T.taylorExpansion (y b)) := fun b =>
    hasBoundedCoeffs_mul (hasBoundedCoeffs_subst (shift_const T) (shift_isIntegral T) ((G'.O_eq _).1 (f b).2)) ⟨‖y b‖, T.taylorExpansion_le (y b)⟩
  have hS : IsBounded (∑ b, subst T.st (f b : series j P) * T.taylorExpansion (y b)) :=
    hasBoundedCoeffs_sum _ _ fun b _ => hb b
  have hmem : renormalization n (∑ b, subst T.st (f b : series j P) * T.taylorExpansion (y b)) ∈ G.O :=
    (G.O_eq _).2 (hasBoundedCoeffs_rename hS)
  have e : ∑ b, initialChartMap T G G' (f b) * thetaSeries T G (y b) = G.ψ ⟨_, hmem⟩ := by
    simp_rw [evalHomZero_apply, translation_apply, ← map_mul, ← map_sum]
    congr 1
    apply Subtype.ext
    simp [map_sum, map_mul]
  rw [e, G.iso]
  exact supNorm_rename hS

lemma isOrthogonal_evalHomZero (hO : T.orthogonalComplement) (hbig : LargeAction k P) {r : ℕ} (y : Fin r → T.KK)
    (hy : ∀ s, (y s : P) ∈ T.ambientAlgebra ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖)
    (f : Fin r → G'.O) (s : Fin r) :
    ‖initialChartMap T G G' (f s)‖ ≤ ‖∑ b, initialChartMap T G G' (f b) * thetaSeries T G (y b)‖ := by
  have h := hO r y hy hyo (idExtension hbig) (fun b => (f b : series j P)) (fun b => (G'.O_eq _).1 (f b).2) s
  simp only [map_id_extension] at h
  rw [norm_evalHomZero, G'.iso, sum_evalHomZero_translation]
  exact h
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (G' : GlobalFrame p j P)

lemma exists_dense_approx (x : G.E) (hx : x ∈ firstExtensionField T G G') (ε : ℝ) (hε : 0 < ε) :
    ∃ d ∈ {x : G.E | ∃ a b : G'.O, x = initialChartMap T G G' a / initialChartMap T G G' b}, ‖x - d‖ < ε := by
  obtain ⟨e, rfl⟩ := hx
  obtain ⟨a, b, hab⟩ := G'.dense e ε hε
  refine ⟨initialChartMap T G G' a / initialChartMap T G G' b, ⟨a, b, rfl⟩, ?_⟩
  rw [← evalHom_comp_sectionHom, ← evalHom_comp_sectionHom, ← map_div₀, ← map_sub, norm_evalHom]
  exact hab

theorem isOrthogonal_basis (hO : T.orthogonalComplement) (hbig : LargeAction k P) {r : ℕ} (y : Fin r → T.KK)
    (hy : ∀ s, (y s : P) ∈ T.ambientAlgebra ∧ ‖y s‖ ≤ 1)
    (hyo : ∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, ‖c s‖ ≤ ‖∑ b, c b * y b‖)
    (c : Fin r → G.E) (hc : ∀ b, c b ∈ firstExtensionField T G G') (s : Fin r) :
    ‖c s‖ ≤ ‖∑ b, c b * thetaSeries T G (y b)‖ := by
  classical
  refine isOrthogonal_of_close (fun b => thetaSeries T G (y b)) (fun b => by rw [norm_translation]; exact (hy b).2)
    {x : G.E | ∃ a b : G'.O, x = initialChartMap T G G' a / initialChartMap T G G' b} ?_ (firstExtensionField T G G') hc
    (exists_dense_approx T G G') s
  intro c hcD s
  choose a d had using hcD
  let a' : Fin r → G'.O := fun b => if initialChartMap T G G' (d b) = 0 then 0 else a b
  let d' : Fin r → G'.O := fun b => if initialChartMap T G G' (d b) = 0 then 1 else d b
  have hd' : ∀ b, initialChartMap T G G' (d' b) ≠ 0 := fun b => by
    simp only [d']; split_ifs with h
    · simp
    · exact h
  have hc' : ∀ b, c b = initialChartMap T G G' (a' b) / initialChartMap T G G' (d' b) := fun b => by
    simp only [a', d']; split_ifs with h
    · rw [had b, h]; simp
    · exact had b
  set Dn := ∏ b, initialChartMap T G G' (d' b) with hDn
  have hDn0 : Dn ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hd' b
  let g : Fin r → G'.O := fun b => a' b * ∏ b' ∈ Finset.univ.erase b, d' b'
  have hg : ∀ b, initialChartMap T G G' (g b) = c b * Dn := fun b => by
    simp only [g, map_mul, map_prod]
    rw [hc' b, hDn, ← Finset.mul_prod_erase Finset.univ (fun b => initialChartMap T G G' (d' b))
      (Finset.mem_univ b)]
    field_simp [hd' b]
  have key := isOrthogonal_evalHomZero T G G' hO hbig y hy hyo g s
  simp_rw [hg] at key
  have e : ∑ b, c b * Dn * thetaSeries T G (y b) = Dn * ∑ b, c b * thetaSeries T G (y b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, norm_mul, norm_mul, mul_comm] at key
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr hDn0)
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
