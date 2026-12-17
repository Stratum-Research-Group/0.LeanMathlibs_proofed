import Desingularization.SemistableReduction.TaylorPolydiscs.SubstitutionMapCloseness
open scoped TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

noncomputable abbrev normedAlgebraSubfield {E : Type u} [NormedField E] (Kh : Subfield E) : NormedAlgebra Kh E :=
  { (inferInstance : Algebra Kh E) with
    norm_smul_le := fun a b => le_of_eq (by rw [Algebra.smul_def, norm_mul]; rfl) }

variable {p : ℕ}

lemma distLe_self_of_one_le {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {m₀ : ℕ}
    (M : Matrix (Fin m₀) (Fin m₀) G.E) {H : Type u} [NormedField H] (T : G.E →+* H) {c : ℝ}
    (hc : 1 ≤ c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T T c := by
  refine ⟨hc, fun a b => ?_⟩
  have h : ‖(M.map T * (M.map T)⁻¹) a b‖ ≤ 1 := by
    by_cases hu : IsUnit (M.map T).det
    · rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
      split_ifs <;> simp
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.mul_zero]
      simp
  exact ⟨h.trans hc, h.trans hc⟩

lemma eq_norm_embedLeft_sub_embedRight {j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {Kh : Subfield G.E} {l : ℝ}
    {z : G.E ⊗[Kh] G.E → ℝ} (R : Realization Kh l z) (a : G.E) :
    z (a ⊗ₜ 1 + (-1) ⊗ₜ a) = ‖R.ι₁ a - R.ι₂ a‖ := by
  have h := R.real 2 ![a, -1] ![1, a]
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    mul_one, neg_one_mul] at h
  rw [h, sub_eq_add_neg]

end Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers

namespace Desingularization.SemistableReduction.UniversalPolydiscs
open Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem of_towerLevels_witnessGap_separatedPoints {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTO : FiniteFiberOrClosedSubfieldTower.{u} k p) (hFC : ExistsWitnessGap.{u} k p) (hFCl : WitnessSetClopenOfGap.{u} k p)
    (hWI : WitnessIndependentOfRealization.{u} k p) (hPt : GraphPointsFiniteSeparated.{u} k p) (hCF : SeparableLocus.ClopenContainsSeparableLocus.{u} p)
    (hN : IntegralInverseFunction.{u}) (hUU : TaylorMapUniquenessDisplacement.{u} p) : Desingularization.NonarchimedeanAnalysis.Polydisc.FiberFiniteOfSeparated k p := by
  intro j P _ _ _ G β hH m₀ r M b c hF hW hc hS
  rcases hTO j P G β hH with hfin | ⟨Kh, hKcl, hKP, hKβ, hKpart, hLev⟩
  · exact hfin
  by_contra hinf
  obtain ⟨c₁, c₂, l₀, h1c₁, hc12, hc2c, hl₀, hgap⟩ := hFC j P G β hH m₀ r M b c hF hW hc hS
  set l : ℝ := (max l₀ 0 + 1) / 2 with hl
  have hm1 := le_max_left l₀ 0
  have hm2 := le_max_right l₀ 0
  have hm3 := max_lt hl₀ zero_lt_one
  have hl0 : 0 < l := by rw [hl]; linarith
  have hll₀ : l₀ < l := by rw [hl]; linarith
  have hl1 : l < 1 := by rw [hl]; linarith
  set γ : ℝ := Real.sqrt ((l + 1) / 2) with hγ
  have hγsq : γ ^ 2 = (l + 1) / 2 := Real.sq_sqrt (by linarith)
  have hlγ : l < γ ^ 2 := by rw [hγsq]; linarith
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγ1 : γ < 1 := by rw [hγ, Real.sqrt_lt' one_pos]; linarith
  obtain ⟨L⟩ := hLev γ hγ0 hγ1
  have hcl := hFCl j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 m₀ r M b c₁ c₂ hF hc12
    (fun z R hw => hgap Kh γ l L hKcl hKP hKβ hll₀ hl0 hlγ hγ0 hγ1 z R hw)
  have : CompleteSpace Kh := hKcl.completeSpace_coe
  have : CharP G.E p := charP_E (k := k) G
  have : CharP Kh p := RingHom.charP Kh.subtype Subtype.val_injective p
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ c : Kh, ‖c‖ = r := fun r hr => by
    obtain ⟨a, ha⟩ := hH.big.onto r hr
    exact ⟨⟨G.ψ (algebraMap P G.O a), hKP a⟩, by rw [← ha]; exact norm_psi_algebraMap G a⟩
  obtain ⟨ρ, s₀, -, -, hP⟩ := hPt j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1
  have hdiag : (fun w => ‖Algebra.TensorProduct.lmul' Kh w‖) ∈
      {z | ∃ R : Realization Kh l z, L.WitnessesDistLe M b R c₁} := by
    have hz₀ : (fun w => ‖Algebra.TensorProduct.lmul' Kh w‖) ∈ tensorSpectrum Kh G.E G.E := by
      refine ⟨fun a b => by simp only [map_mul, norm_mul], fun a b => ?_, fun a b => ?_⟩
      · simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
      · simp only [Algebra.TensorProduct.lmul'_apply_tmul, norm_mul]
    obtain ⟨⟨R⟩, -⟩ := hWI j P G β hH Kh γ l L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 _ hz₀
    have h12 : R.ι₁ = R.ι₂ := by
      ext a
      have h := eq_norm_embedLeft_sub_embedRight R a
      rw [← sub_eq_zero, ← norm_eq_zero, ← h]
      simp [Algebra.TensorProduct.lmul'_apply_tmul]
    have hx : ‖R.x‖ ≤ l := (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
    have hcard := (hP R.H R.ι₁ R.x R.iso.1 hx).2.2 inferInstance
    obtain ⟨e, T, he⟩ : ∃ e T, L.IsGraphPoint R.ι₁ R.x e T := by
      by_contra hno
      push Not at hno
      have h0 : {e | ∃ T, L.IsGraphPoint R.ι₁ R.x e T} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨T, hT⟩ => hno e T hT
      rw [h0, Set.encard_empty] at hcard
      have hne : (p ^ L.r : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      exact hne (by exact_mod_cast hcard.symm)
    have he' : L.IsGraphPoint R.ι₂ R.x e T := by rw [← h12]; exact he
    exact ⟨R, e, e, T, T, he, he', fun _ => rfl, distLe_self_of_one_le M T h1c₁⟩
  obtain ⟨s, hsep, hs⟩ := @hCF Kh G.E _ _ _ _ _ _ (normedAlgebraSubfield Kh) _
    {z | ∃ R : Realization Kh l z, L.WitnessesDistLe M b R c₁} honto hcl hdiag
  obtain ⟨Q, _, _, _, ξ, S, hξ, hSinf, hSp⟩ := exists_infinite_agreeWithinDistance_of_fiber_infinite (k := k) hUU hN G β hH hinf
  have hagree : ∀ T ∈ S, ∀ x ∈ Kh, T x = ξ x := fun T hT x hx => by
    obtain ⟨d, hd, hp⟩ := hSp T hT
    exact (hKpart Q ξ T d hd hp x hx).symm
  have hpos : 0 < Module.finrank L.σ.fieldRange G.E := by
    rw [L.deg]; exact pow_pos (Fact.out : p.Prime).pos _
  have : FiniteDimensional L.σ.fieldRange G.E := Module.finite_of_finrank_pos hpos
  obtain ⟨T, hT, T', hT', hsTT, x, hx, hne⟩ := exists_pair_eqOn_ne_of_infinite Kh L.σ.fieldRange s
    (fun a ha => (hsep a ha).isIntegral) ξ S hSinf hagree
  obtain ⟨dT, hdT, hpT⟩ := hSp T hT
  obtain ⟨dT', hdT', hpT'⟩ := hSp T' hT'
  have hKTT : ∀ a ∈ Kh, T a = T' a := fun a ha =>
    (hagree T hT a ha).trans (hagree T' hT' a ha).symm
  let _ : Algebra Kh Q := (ξ.comp Kh.subtype).toAlgebra
  let fT : G.E →ₐ[Kh] Q := { T with commutes' := fun r => hagree T hT r r.2 }
  let fT' : G.E →ₐ[Kh] Q := { T' with commutes' := fun r => hagree T' hT' r r.2 }
  have hpm : ∀ a b : G.E, Algebra.TensorProduct.productMap fT fT' (a ⊗ₜ b) = T a * T' b :=
    fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  let z : G.E ⊗[Kh] G.E → ℝ := fun w => ‖Algebra.TensorProduct.productMap fT fT' w‖
  have hz : z ∈ tensorSpectrum Kh G.E G.E := by
    refine ⟨fun a b => by simp only [z, map_mul, norm_mul], fun a b => ?_, fun a b => ?_⟩
    · simp only [z, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
    · simp only [z, hpm, norm_mul, (hpT.1.1 a).2, (hpT'.1.1 b).2]
  have hzs : ∀ a ∈ s, z (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0 := fun a ha => by
    simp only [z, map_sub, hpm, map_one, mul_one, one_mul, hsTT a ha, sub_self, norm_zero]
  obtain ⟨R, hWR⟩ := hs z hz hzs
  have hreal : ∀ a, ‖R.ι₁ a - R.ι₂ a‖ = ‖T a - T' a‖ := fun a => by
    rw [← eq_norm_embedLeft_sub_embedRight R a]
    simp only [z, map_add, hpm, map_one, map_neg, mul_one, neg_one_mul, sub_eq_add_neg]
  have hdist : ∀ a, ‖R.ι₁ a - R.ι₂ a‖ ≤ max dT dT' * ‖a‖ := fun a => by
    rw [hreal]
    have e : T a - T' a = (T a - ξ a) - (T' a - ξ a) := by ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact (hpT.2 a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hpT'.2 a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hclose := norm_embed_sub_substMap_le hPt hH L hKcl hKP hKβ hl0 hlγ hγ0 hγ1 hS (hc12.le.trans hc2c) R hWR
    (max_lt hdT hdT') hdist
  have hclose' : ∀ y, ‖T (L.σ y) - T' (L.σ y)‖ ≤ l / γ * ‖y‖ := fun y => by
    rw [← hreal]; exact hclose y
  have heq := apply_substMap_eq_of_close (k := k) hUU hN L hl0 hlγ hγ0 hγ1 T T' (fun y => (hpT.1.1 y).2) hKTT hclose'
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
  exact hne (heq y)

end Desingularization.SemistableReduction.UniversalPolydiscs
