import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PowerSeriesSubstitution
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma isBounded_of_integers (c : U.O) : IsBounded (c : series j P) := (U.O_eq c).1 c.2

lemma norm_integersEmbedding (c : U.O) : ‖U.jO c‖ = supNorm (c : series j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp)
    (fun c' _ i => by rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => c)
  simp only [map_one, mul_one, Fin.sum_univ_one, forall_const] at h
  exact le_antisymm ((h _ (supNorm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

lemma integersEmbedding_injective {c c' : U.O} (h : U.jO c = U.jO c') : c = c' := by
  rw [← sub_eq_zero] at h ⊢
  rw [← map_sub] at h
  have h2 := norm_integersEmbedding U (c - c')
  rw [h, norm_zero] at h2
  exact Subtype.ext (by
    have := eq_zero_of_supNorm_eq_zero (isBounded_of_integers U (c - c')) h2.symm
    simpa using this)

def fieldInclusion : U.K' →+* U.AA where
  toFun a := ⟨a, U.aff.2.2.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma fieldInclusion_coe (a : U.K') : ((fieldInclusion U a : U.AA) : P) = a := rfl

lemma ringEmbedding_fieldInclusion (a : U.K') : U.jA (fieldInclusion U a) = U.jO (U.taylorExpansion a) := U.compat a

lemma supNorm_taylor (a : U.K') : supNorm (U.taylorExpansion a : series j P) = ‖(a : P)‖ := by
  apply le_antisymm
  · exact supNorm_le (norm_nonneg _) (U.taylorExpansion_le a)
  · have := norm_coeff_le_supNorm (isBounded_of_integers U (U.taylorExpansion a)) 0
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff] at this

lemma norm_ringEmbedding (y : U.AA) : ‖U.jA y‖ = ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [this, map_zero, norm_zero]; simp
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hln; exact hy (norm_eq_zero.1 hln.symm)
  let li : U.K' := ⟨l⁻¹, U.le₁ (U.P₀.inv_mem hl)⟩
  let lk : U.K' := ⟨l, U.le₁ hl⟩
  let m : U.AA := y * fieldInclusion U li
  have hm : ‖(m : P)‖ = 1 := by
    have e : ((m : U.AA) : P) = (y : P) * l⁻¹ := rfl
    rw [e, norm_mul, norm_inv, hln]; exact mul_inv_cancel₀ (norm_ne_zero_iff.2 hy)
  have h := U.orthO 1 (fun _ => m) (fun _ => hm.le)
    (fun c' _ i => by rw [Fin.sum_univ_one, Subsingleton.elim i 0, norm_mul, hm, mul_one])
    (fun _ => U.taylorExpansion lk)
  simp only [Fin.sum_univ_one, forall_const] at h
  have hy' : y = fieldInclusion U lk * m := by
    apply Subtype.ext
    simp only [m, Subring.coe_mul, fieldInclusion_coe, lk, li]
    field_simp
  have e : U.jO (U.taylorExpansion lk) * U.jA m = U.jA y := by rw [← ringEmbedding_fieldInclusion, ← map_mul, ← hy']
  rw [e, supNorm_taylor] at h
  have : ‖((lk : U.K') : P)‖ = ‖(y : P)‖ := hln
  rw [this] at h
  exact le_antisymm ((h _ (norm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U)

lemma charP_integers : CharP U.O p := charP_of_injective_algebraMap (algebraMap P U.O).injective p

lemma charP_powerSeries_integers : CharP (PowerSeries U.O) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries U.O)).injective p

lemma charP_powerSeries_perfectSubring : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries P)).injective p

noncomputable def substitutionAlgebraHom : U.AA →+* PowerSeries U.AA :=
  liftSeries U.AA.subtype (fun _ _ h => Subtype.ext h) B.ψ
    (fun y n => ⟨PowerSeries.coeff n (B.ψ y), (B.mem y n).1⟩) (fun _ _ => rfl)

lemma coe_coeff_substMapRing (y : U.AA) (n : ℕ) :
    ((PowerSeries.coeff n (substitutionAlgebraHom U B y) : U.AA) : P) = PowerSeries.coeff n (B.ψ y) := by
  unfold substitutionAlgebraHom liftSeries
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma map_substMapRing (y : U.AA) : PowerSeries.map U.AA.subtype (substitutionAlgebraHom U B y) = B.ψ y :=
  map_powerSeriesLift _ _ _ _ _ y

noncomputable def fieldGenerator (a : U.K') (n : ℕ) : U.K' :=
  if h : n = 0 then a else
    ⟨PowerSeries.coeff n (B.ψ (fieldInclusion U a)), (B.base (fieldInclusion U a) a.2 n (Nat.pos_of_ne_zero h)).1⟩

lemma generatorField_spec (a : U.K') (n : ℕ) :
    U.K'.subtype (fieldGenerator U B a n) = PowerSeries.coeff n ((B.ψ.comp (fieldInclusion U)) a) := by
  unfold fieldGenerator
  split_ifs with h
  · subst h; simp [B.zero, fieldInclusion_coe]
  · rfl

noncomputable def substitutionFieldHom : U.K' →+* PowerSeries U.K' :=
  liftSeries U.K'.subtype (fun _ _ h => Subtype.ext h) (B.ψ.comp (fieldInclusion U)) (fieldGenerator U B) (generatorField_spec U B)

lemma coe_coeff_substMapField (a : U.K') (n : ℕ) :
    ((PowerSeries.coeff n (substitutionFieldHom U B a) : U.K') : P) = PowerSeries.coeff n (B.ψ (fieldInclusion U a)) := by
  unfold substitutionFieldHom liftSeries
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  exact generatorField_spec U B a n

lemma constantCoeff_substMapField (a : U.K') : PowerSeries.coeff 0 (substitutionFieldHom U B a) = a :=
  Subtype.ext (by rw [coe_coeff_substMapField, B.zero, fieldInclusion_coe])

lemma substMapRing_fieldInclusion (a : U.K') : substitutionAlgebraHom U B (fieldInclusion U a) = PowerSeries.map (fieldInclusion U) (substitutionFieldHom U B a) := by
  ext n
  rw [coe_coeff_substMapRing, PowerSeries.coeff_map, fieldInclusion_coe, coe_coeff_substMapField]

lemma coe_algebraMap_integers (x : P) : ((algebraMap P U.O x : U.O) : series j P) = MvPowerSeries.C x := by
  simp [MvPowerSeries.algebraMap_apply]

lemma taylor_of_perfectRing (a : U.K') (ha : ∀ N, ∃ μ : U.K', μ ^ p ^ N = a) :
    U.taylorExpansion a = algebraMap P U.O a := by
  have := charP_integers U
  apply Subtype.ext
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff]
    simp [MvPowerSeries.algebraMap_apply]
  · obtain ⟨μ, rfl⟩ := ha I.degree
    have e : U.taylorExpansion (μ ^ p ^ I.degree) - algebraMap P U.O ((μ ^ p ^ I.degree : U.K') : P) =
        (U.taylorExpansion μ - algebraMap P U.O (μ : P)) ^ p ^ I.degree := by
      rw [sub_pow_char_pow, map_pow, SubmonoidClass.coe_pow, map_pow]
    have hs : support 1 ((U.taylorExpansion μ - algebraMap P U.O (μ : P) : U.O) : series j P) := by
      intro J hJ
      have : J = 0 := by
        exact (Finsupp.degree_eq_zero_iff J).1 (by omega)
      subst this
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [U.taylorExpansion_coeff, MvPowerSeries.algebraMap_apply]
    have h2 := (hs.pow (p ^ I.degree)) I (by
      rw [one_mul]; exact Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    rw [← SubmonoidClass.coe_pow, ← e] at h2
    have h3 : MvPowerSeries.coeff I ((algebraMap P U.O ((μ ^ p ^ I.degree : U.K') : P) : U.O) :
        series j P) = 0 := by
      rw [coe_algebraMap_integers, MvPowerSeries.coeff_C, if_neg hI]
    rw [Subalgebra.coe_sub, map_sub, h3, sub_zero] at h2
    rw [h2, h3]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
