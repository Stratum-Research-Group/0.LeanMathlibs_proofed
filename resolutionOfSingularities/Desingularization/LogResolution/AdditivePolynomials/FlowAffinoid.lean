import Desingularization.LogResolution.AdditivePolynomials.HasseTaylor
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma hasBoundedCoeffs_coe_boundedSeries (c : U.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq c).1 c.2

lemma norm_ofBoundedSeries (c : U.O) : ‖U.jO c‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp)
    (fun c' _ i => by rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => c)
  simp only [map_one, mul_one, Fin.sum_univ_one, forall_const] at h
  exact le_antisymm ((h _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

lemma eq_of_ofBoundedSeries_eq {c c' : U.O} (h : U.jO c = U.jO c') : c = c' := by
  rw [← sub_eq_zero] at h ⊢
  rw [← map_sub] at h
  have h2 := norm_ofBoundedSeries U (c - c')
  rw [h, norm_zero] at h2
  exact Subtype.ext (by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe_boundedSeries U (c - c')) h2.symm
    simpa using this)

def subfieldToAffinoid : U.K' →+* U.AA where
  toFun a := ⟨a, U.aff.2.2.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coe_subfieldToAffinoid (a : U.K') : ((subfieldToAffinoid U a : U.AA) : P) = a := rfl

lemma ofAdjoinRange_subfieldToAffinoid (a : U.K') : U.jA (subfieldToAffinoid U a) = U.jO (U.taylor a) := U.compat a

lemma supNorm_taylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le a)
  · have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_coe_boundedSeries U (U.taylor a)) 0
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor] at this

lemma norm_ofAdjoinRange (y : U.AA) : ‖U.jA y‖ = ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [this, map_zero, norm_zero]; simp
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hln; exact hy (norm_eq_zero.1 hln.symm)
  let li : U.K' := ⟨l⁻¹, U.le₁ (U.P₀.inv_mem hl)⟩
  let lk : U.K' := ⟨l, U.le₁ hl⟩
  let m : U.AA := y * subfieldToAffinoid U li
  have hm : ‖(m : P)‖ = 1 := by
    have e : ((m : U.AA) : P) = (y : P) * l⁻¹ := rfl
    rw [e, norm_mul, norm_inv, hln]; exact mul_inv_cancel₀ (norm_ne_zero_iff.2 hy)
  have h := U.orthO 1 (fun _ => m) (fun _ => hm.le)
    (fun c' _ i => by rw [Fin.sum_univ_one, Subsingleton.elim i 0, norm_mul, hm, mul_one])
    (fun _ => U.taylor lk)
  simp only [Fin.sum_univ_one, forall_const] at h
  have hy' : y = subfieldToAffinoid U lk * m := by
    apply Subtype.ext
    simp only [m, Subring.coe_mul, coe_subfieldToAffinoid, lk, li]
    field_simp
  have e : U.jO (U.taylor lk) * U.jA m = U.jA y := by rw [← ofAdjoinRange_subfieldToAffinoid, ← map_mul, ← hy']
  rw [e, supNorm_taylor] at h
  have : ‖((lk : U.K') : P)‖ = ‖(y : P)‖ := hln
  rw [this] at h
  exact le_antisymm ((h _ (norm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

lemma charP_boundedSeries : CharP U.O p := charP_of_injective_algebraMap (algebraMap P U.O).injective p

lemma charP_powerSeries_boundedSeries : CharP (PowerSeries U.O) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries U.O)).injective p

lemma charP_powerSeries : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries P)).injective p

noncomputable def flowAffinoid : U.AA →+* PowerSeries U.AA :=
  powerSeriesCodRestrict U.AA.subtype (fun _ _ h => Subtype.ext h) B.ψ
    (fun y n => ⟨PowerSeries.coeff n (B.ψ y), (B.mem y n).1⟩) (fun _ _ => rfl)

lemma coe_coeff_flowAffinoid (y : U.AA) (n : ℕ) :
    ((PowerSeries.coeff n (flowAffinoid U B y) : U.AA) : P) = PowerSeries.coeff n (B.ψ y) := by
  unfold flowAffinoid powerSeriesCodRestrict
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma map_flowAffinoid (y : U.AA) : PowerSeries.map U.AA.subtype (flowAffinoid U B y) = B.ψ y :=
  map_powerSeriesCodRestrict _ _ _ _ _ y

noncomputable def subfieldFlowCoeff (a : U.K') (n : ℕ) : U.K' :=
  if h : n = 0 then a else
    ⟨PowerSeries.coeff n (B.ψ (subfieldToAffinoid U a)), (B.base (subfieldToAffinoid U a) a.2 n (Nat.pos_of_ne_zero h)).1⟩

lemma subtype_subfieldFlowCoeff (a : U.K') (n : ℕ) :
    U.K'.subtype (subfieldFlowCoeff U B a n) = PowerSeries.coeff n ((B.ψ.comp (subfieldToAffinoid U)) a) := by
  unfold subfieldFlowCoeff
  split_ifs with h
  · subst h; simp [B.zero, coe_subfieldToAffinoid]
  · rfl

noncomputable def flowSubfield : U.K' →+* PowerSeries U.K' :=
  powerSeriesCodRestrict U.K'.subtype (fun _ _ h => Subtype.ext h) (B.ψ.comp (subfieldToAffinoid U)) (subfieldFlowCoeff U B) (subtype_subfieldFlowCoeff U B)

lemma coe_coeff_flowSubfield (a : U.K') (n : ℕ) :
    ((PowerSeries.coeff n (flowSubfield U B a) : U.K') : P) = PowerSeries.coeff n (B.ψ (subfieldToAffinoid U a)) := by
  unfold flowSubfield powerSeriesCodRestrict
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  exact subtype_subfieldFlowCoeff U B a n

lemma coeff_zero_flowSubfield (a : U.K') : PowerSeries.coeff 0 (flowSubfield U B a) = a :=
  Subtype.ext (by rw [coe_coeff_flowSubfield, B.zero, coe_subfieldToAffinoid])

lemma flowAffinoid_subfieldToAffinoid (a : U.K') : flowAffinoid U B (subfieldToAffinoid U a) = PowerSeries.map (subfieldToAffinoid U) (flowSubfield U B a) := by
  ext n
  rw [coe_coeff_flowAffinoid, PowerSeries.coeff_map, coe_subfieldToAffinoid, coe_coeff_flowSubfield]

lemma coe_algebraMap_boundedSeries (x : P) : ((algebraMap P U.O x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C x := by
  simp [MvPowerSeries.algebraMap_apply]

lemma taylor_eq_algebraMap_of_exists_pow_eq (a : U.K') (ha : ∀ N, ∃ μ : U.K', μ ^ p ^ N = a) :
    U.taylor a = algebraMap P U.O a := by
  have := charP_boundedSeries U
  apply Subtype.ext
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor]
    simp [MvPowerSeries.algebraMap_apply]
  · obtain ⟨μ, rfl⟩ := ha I.degree
    have e : U.taylor (μ ^ p ^ I.degree) - algebraMap P U.O ((μ ^ p ^ I.degree : U.K') : P) =
        (U.taylor μ - algebraMap P U.O (μ : P)) ^ p ^ I.degree := by
      rw [sub_pow_char_pow, map_pow, SubmonoidClass.coe_pow, map_pow]
    have hs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 ((U.taylor μ - algebraMap P U.O (μ : P) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      intro J hJ
      have : J = 0 := by
        exact (Finsupp.degree_eq_zero_iff J).1 (by omega)
      subst this
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [U.constantCoeff_taylor, MvPowerSeries.algebraMap_apply]
    have h2 := (hs.pow (p ^ I.degree)) I (by
      rw [one_mul]; exact Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    rw [← SubmonoidClass.coe_pow, ← e] at h2
    have h3 : MvPowerSeries.coeff I ((algebraMap P U.O ((μ ^ p ^ I.degree : U.K') : P) : U.O) :
        Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
      rw [coe_algebraMap_boundedSeries, MvPowerSeries.coeff_C, if_neg hI]
    rw [Subalgebra.coe_sub, map_sub, h3, sub_zero] at h2
    rw [h2, h3]

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
