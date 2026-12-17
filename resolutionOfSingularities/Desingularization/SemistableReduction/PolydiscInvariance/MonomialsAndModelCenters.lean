import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.BallSupremumIdealNorm
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
section
variable {K : Type u} [Field K] [Algebra k K]

def IsMonomialFor (R : Subalgebra k K) (p m : K) : Prop := m ∈ R ∧ m ≠ 0 ∧ p ∈ Desingularization.LogRegularModels.radical R {m}

theorem isMonomial_one {R : Subalgebra k K} {p : K} (hp : p ∈ R) : IsMonomialFor R p 1 :=
  ⟨one_mem R, one_ne_zero, hp, 1, by rw [pow_one, mem_spanIn_singleton]; exact ⟨p, hp, by ring⟩⟩

theorem isMonomial_mul {R : Subalgebra k K} {p m m' : K} (h : IsMonomialFor R p m) (h' : IsMonomialFor R p m') : IsMonomialFor R p (m * m') :=
  ⟨mul_mem h.1 h'.1, mul_ne_zero h.2.1 h'.2.1, mem_radical_singleton_mul h.2.2 h'.2.2⟩

theorem isMonomial_prod {R : Subalgebra k K} {p : K} (hp : p ∈ R) (s : Finset K) (f : K → K) (h : ∀ e ∈ s, IsMonomialFor R p (f e)) :
    IsMonomialFor R p (∏ e ∈ s, f e) :=
  Finset.prod_induction _ (IsMonomialFor R p) (fun _ _ h h' => isMonomial_mul h h') (isMonomial_one hp) h

theorem isUnitIn_of_mem_radical {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hR : R ≤ w.R) {p m : K} (hp : Desingularization.LogRegularModels.IsUnitIn w.R p)
    (h : p ∈ Desingularization.LogRegularModels.radical R {m}) (hm : m ∈ w.R) : Desingularization.LogRegularModels.IsUnitIn w.R m := by
  obtain ⟨-, n, hn⟩ := h
  obtain ⟨a, ha, hpa⟩ := mem_spanIn_singleton.1 hn
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.2.1
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hpa; exact hpn hpa
  refine ⟨hm, hm0, ?_⟩
  have : m⁻¹ = a * (p⁻¹) ^ n := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ hpn, hpa]; field_simp
  rw [this]
  exact mul_mem (hR ha) (pow_mem hp.2.2 n)

end

theorem ballIn_iff_ballIn_of_isModelCenter (hL : LocalAlgebraInputs k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k) (hSA : CoeffSpanProperties k)
    (A : LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) (x y : Subalgebra k A.K) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
    (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (r : ℝ) (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    (hw : w ∈ A.F.tube A.space) (hx : IsCenterOnNormalizedBlowup A.F W w x) (hy : IsCenterOnNormalizedBlowup A.F t w y) (hxy : Desingularization.LogRegularModels.Dominates x y) (hτ : IsDeformation τ)
    (hT : IsLogTranslation c 1 τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (W' : Desingularization.LogRegularModels.IdealSheaf k A.K) (x' : Subalgebra k A.K)
    (hx' : IsCenterOnNormalizedBlowup A.F W' w x') (hLogBlowupPoint : IsLogBlowupPoint A.uniformizerIdeal x x') : (BallInUnitBall A.uniformizerIdeal τ x' w r ↔ BallInUnitBall A.uniformizerIdeal τ x w r) := by
  obtain ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, -⟩ := exists_generator_attaining_idealNorm_of_dominates hL A.pp hW hw hx hy hxy
  have hcx := hx.2
  have hcy := hy.2
  have hdx : Desingularization.LogRegularModels.Dominates x R₁ := dominates_trans hxy hd
  have hdx' : Desingularization.LogRegularModels.Dominates x' R₁ := dominates_trans hLogBlowupPoint.1 hdx
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyloc : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxloc : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hx'loc : IsLocalSubalgebra x' := hL.valuation_point.cen_loc hx'.2
  have hπy : A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {p} := pullback_boundaryIdeal_eq_spanIn_singleton hL hR₁ hp hyloc hd
  have hπyR : A.uniformizerIdeal y ⊆ y := by
    rw [hπy]; exact spanIn_subset_of_subset (by simpa using hd.1 hpR)
  have hp0 : p ≠ 0 := hpU.2.1
  have hpBd : IsBoundedOnPolydisc w (fun _ => r) (τ p) (w.v p) :=
    isBoundedOnPolydisc_of_hasCoeffsIn_spanIn hWeightedBoundProperties hcy (hasCoeffsIn_spanIn_apply_generator_of_isLogTranslation hL hSA hyPt hπyR c τ hτ hT hπy hp0) (hd.1 hpR) hr0 hr1
  have hρ : ∀ _ : Fin c.r ⊕ Fin c.c ⊕ Fin c.d, (0 : ℝ) ≤ r := fun _ => hr0
  have hpx : p ∈ x := hdx.1 hpR
  have hpx' : p ∈ x' := hdx'.1 hpR
  have hmx := fun {m : A.K} => mem_monomials_pullback_iff hL hR₁ hp hxloc hdx (m := m)
  have hmx' := fun {m : A.K} => mem_monomials_pullback_iff hL hR₁ hp hx'loc hdx' (m := m)
  constructor
  · intro h
    exact ⟨fun f hf => h.1 f (hLogBlowupPoint.1.1 hf), fun m hm => h.2 m (hmx'.2 ⟨hLogBlowupPoint.1.1 hm.1, hm.2.1,
      mem_radical_of_le hLogBlowupPoint.1.1 (hmx.1 hm).2.2⟩)⟩
  · intro hB
    classical
    obtain ⟨E, hEf, hE, hx'sp⟩ := hLogBlowupPoint.2
    have monoBd : ∀ m, IsMonomialFor x p m → IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m) :=
      fun m hm => hB.2 m (hmx.2 hm)
    choose! num hnum den hden heq using hE
    set b : A.K := ∏ e ∈ hEf.toFinset, den e with hb
    have hbM : IsMonomialFor x p b := isMonomial_prod hpx _ _ fun e he => hmx.1 (hden e (hEf.mem_toFinset.1 he))
    have hEx' : ∀ e ∈ E, e ∈ x' := fun e he =>
      (hL.base.spec_iff.1 hx'sp).2.1 (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
    have heb : ∀ e ∈ E, e * b = num e * ∏ e' ∈ hEf.toFinset.erase e, den e' := by
      intro e he
      have hd0 : den e ≠ 0 := (hden e he).2.1
      have h1 := heq e he
      rw [eq_div_iff hd0] at h1
      rw [hb, ← Finset.mul_prod_erase _ _ (hEf.mem_toFinset.2 he), ← mul_assoc, h1]
    have hebM : ∀ e ∈ E, IsMonomialFor x p (e * b) := by
      intro e he
      rw [heb e he]
      exact isMonomial_mul (hmx.1 (hnum e he)) (isMonomial_prod hpx _ _ fun e' he' =>
        hmx.1 (hden e' (hEf.mem_toFinset.1 (Finset.mem_of_mem_erase he'))))
    have hb0 : b ≠ 0 := hbM.2.1
    set T : Set A.K := insert b ((fun e => e * b) '' E) with hT'
    have hTx : T ⊆ x := by
      rintro z (rfl | ⟨e, he, rfl⟩)
      · exact hbM.1
      · exact (hebM e he).1
    have hbU : Desingularization.LogRegularModels.IsUnitIn w.R b := isUnitIn_of_mem_radical hcx.1 hpU hbM.2.2 (hcx.1 hbM.1)
    have hTBd : ∀ f ∈ T, IsBoundedOnPolydisc w (fun _ => r) (τ f) (w.v b) := by
      rintro z (rfl | ⟨e, he, rfl⟩)
      · exact monoBd _ hbM
      · refine hWeightedBoundProperties.mono (monoBd _ (hebM e he)) (fun _ => ⟨hr0, le_rfl⟩) ?_
        rw [w.mul e (hx'.2.1 (hEx' e he)) b (hcx.1 hbM.1)]
        have := toFun_le_one_of_hasCenter hx'.2 (hEx' e he)
        have := w.nonneg b
        nlinarith
    have hadj : Algebra.adjoin k ((x : Set A.K) ∪ (fun f => f / b) '' T) =
        Algebra.adjoin k ((x : Set A.K) ∪ E) := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro z (hz | ⟨f, (rfl | ⟨e, he, rfl⟩), rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hz)
        · simp only [div_self hb0]; exact one_mem _
        · simp only [mul_div_cancel_right₀ _ hb0]; exact Algebra.subset_adjoin (Or.inr he)
      · rw [Algebra.adjoin_le_iff]
        rintro z (hz | he)
        · exact Algebra.subset_adjoin (Or.inl hz)
        · exact Algebra.subset_adjoin (Or.inr ⟨z * b, Or.inr ⟨z, he, rfl⟩, mul_div_cancel_right₀ _ hb0⟩)
    have hx'b : x' ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart x T b) := by
      show x' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((x : Set A.K) ∪ (fun f => f / b) '' T)))
      rw [hadj]; exact hx'sp
    have hall' : ∀ f ∈ x', IsBoundedOnPolydisc w (fun _ => r) (τ f) 1 :=
      hBU.up τ hρ hτ (hL.base.pt hxPt).2.1 hcx.1 hTx (Set.mem_insert b _) hbU hB.1 hTBd hx'b hx'.2
    exact ⟨hall', fun m hm => hBU.mono τ hρ hτ hx'.2.1 hall' hpx' hpU hpBd hm.1 (hmx'.1 hm).2.2⟩

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
