import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogDerivationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

theorem cotangentMatrixCokernelBound (p : ℕ) [Fact p.Prime] : CotangentMatrixCokernelBound.{u} p := by
  classical
  intro Λ K _ _ _ O _ _ _ V π U c d m a Et Tt j τ₀ J b qE bT qT _ _ hGG hNN _ _
  set FFs := c.C.definingEquation p with hFFs
  set ξ := MvPowerSeries.constantCoeff (J FFs) with hξ
  have hξj : ξ = j FFs := hGG.1 FFs
  have hker : ∀ x ∈ Ideal.span {FFs}, (Ideal.Quotient.mk (Ideal.span {ξ})).comp j x = 0 := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [RingHom.comp_apply, map_mul, ← hξj, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ξ)
  let jq : c.S ⧸ Ideal.span {FFs} →+* UntiltRing V ξ :=
    Ideal.Quotient.lift (Ideal.span {FFs}) ((Ideal.Quotient.mk (Ideal.span {ξ})).comp j) hker
  have hjq : ∀ s, jq (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := fun s => rfl
  let jbar : (Fin c.n → c.S ⧸ Ideal.span {FFs}) → (Fin c.n → UntiltRing V ξ) := fun v k => jq (v k)
  set θ := cotangentMatrix V (J FFs) (fun i => J (Et i)) qE (fun l => J (Tt l)) qT with hθ
  let Rng := LinearMap.range θ.mulVecLin
  have hcol : ∀ col, (fun k => θ k col) ∈ Rng := fun col =>
    ⟨Pi.single col 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
  have hdv : ∀ s, jbar (derivVector FFs (c.C.logDerivation Fact.out) s) =
      fun k => Ideal.Quotient.mk (Ideal.span {ξ}) (MvPowerSeries.coeff (Finsupp.single k 1) (J s)) := by
    intro s; funext k
    simp only [jbar, derivVector, hjq, coeff_single_one_eq_logDerivation c.C j J hGG k s]
  have h0 : jbar (derivVector FFs (c.C.logDerivation Fact.out) FFs) ∈ Rng := by
    have := Rng.neg_mem (hcol (Fin.castAdd m (0 : Fin (d + 1))))
    convert this using 1
    funext k
    rw [hdv]
    simp [θ, cotangentMatrix, Fin.append_left, map_neg]
    rfl
  have hqE : ∀ (g : c.S) (q : WittVector p O), (fun k => cotangentClass V (J FFs) (J g) q k) ∈ Rng →
      jbar (derivVector FFs (c.C.logDerivation Fact.out) g) ∈ Rng := by
    intro g q hg
    have := Rng.add_mem hg (Rng.smul_mem (Ideal.Quotient.mk (Ideal.span {ξ}) q) h0)
    convert this using 1
    funext k
    rw [hdv, hdv]
    simp only [cotangentClass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← MvPowerSeries.c_eq_algebraMap, map_sub,
      MvPowerSeries.coeff_C_mul, map_mul]
    ring
  have hgen : ∀ x ∈ derivSpanSubmodule FFs (c.C.logDerivation Fact.out) (Fin.append Et Tt), jbar x ∈ Rng := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact h0
      · refine Fin.addCases (fun i => ?_) (fun l => ?_) i
        · dsimp only
          rw [Fin.append_left]
          refine hqE _ (qE i) ?_
          convert hcol (Fin.castAdd m (Fin.succ i)) using 1
          funext k
          simp [θ, cotangentMatrix, Fin.append_left]
        · dsimp only
          rw [Fin.append_right]
          refine hqE _ (qT l) ?_
          convert hcol (Fin.natAdd (d + 1) l) using 1
          funext k
          simp [θ, cotangentMatrix, Fin.append_right]
    | zero =>
      have : jbar 0 = 0 := funext fun k => map_zero jq
      rw [this]; exact Rng.zero_mem
    | add x y _ _ hx hy =>
      have := Rng.add_mem hx hy
      convert this using 1
      funext k; simp [jbar]
    | smul r x _ hx =>
      have := Rng.smul_mem (jq r) hx
      convert this using 1
      funext k; simp [jbar]
  have hk : ∀ k : Fin c.n, ∃ ck : Fin (d + 1 + m) → UntiltRing V ξ,
      θ.mulVec ck = (Ideal.Quotient.mk (Ideal.span {ξ}) (j c.C.monomial)) ^ a • Pi.single k 1 := by
    intro k
    obtain ⟨ck, hck⟩ := hgen _ (hNN (Pi.single k 1))
    refine ⟨ck, ?_⟩
    rw [Matrix.mulVecLin_apply] at hck
    rw [hck]
    funext i
    simp only [jbar, Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
    rw [hjq]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  choose ck hck using hk
  refine ⟨Matrix.of fun col k => Ideal.Quotient.mk (Ideal.span {ξ}) (j c.C.monomial) * ck k col, ?_⟩
  ext i k
  have := congrFun (hck k) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  calc ∑ x, θ i x * (Ideal.Quotient.mk (Ideal.span {ξ}) (j c.C.monomial) * ck k x)
      = Ideal.Quotient.mk (Ideal.span {ξ}) (j c.C.monomial) * ∑ x, θ i x * ck k x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
        rw [this, Pi.single_apply]
        split_ifs <;> ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
