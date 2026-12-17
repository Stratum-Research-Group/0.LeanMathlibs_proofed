import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DerivSpanSubmodule
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.ChartCoordinates
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section

variable {S : Type u} [CommRing S] {FF : S} {n : ℕ} {D : Fin n → Derivation ℤ S S}
variable {N : Submodule (S ⧸ Ideal.span {FF}) (Fin n → S ⧸ Ideal.span {FF})}

theorem powSmulDerivMem_zero_of_mvPolynomial (hFF : derivVector FF D FF ∈ N) {Λ : Type v} [CommRing Λ] {σ : Type*}
    (ψ : MvPolynomial σ Λ →+* S ⧸ Ideal.span {FF}) (w : S ⧸ Ideal.span {FF})
    (hΛ : ∀ l : Λ, PowSmulDerivMem (D := D) N w 0 (ψ (MvPolynomial.C l)))
    (hY : ∀ i, PowSmulDerivMem (D := D) N w 0 (ψ (MvPolynomial.X i))) (P : MvPolynomial σ Λ) :
    PowSmulDerivMem (D := D) N w 0 (ψ P) := by
  let R := (powSmulDerivMemSubring (D := D) (N := N) hFF w 0).comap ψ
  show P ∈ R
  induction P using MvPolynomial.induction_on with
  | C a => exact hΛ a
  | add P Q hP hQ => exact R.add_mem hP hQ
  | mul_X P i hP => exact R.mul_mem hP (hY i)

end

section

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]

theorem toQuotient_prod_coordinate_pow {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K} (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) :
    ch.fch.ι (∏ i, ch.xA i ^ ch.C.α i) = Ideal.Quotient.mk (Ideal.span {ch.C.definingEquation p}) ch.C.monomial := by
  classical
  rw [map_prod, StrictLogChart.monomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ ch.C.xs
  · rw [ch.hx i]
  · rw [ch.C.α_zero i hi, pow_zero, pow_zero]

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound in
theorem exists_cokernelBoundOnChart [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ}
    {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) {S : EmbeddedPointData.{u} Λ p e t} {j : ℕ}
    {H : BundledBoundaryVariety.{u} Λ p t j} (ym : EquivariantMapToProductAffineSpace S H) (b : Fin (S.N + 1)) (yb : Fin (S.N + 1) → ym.η)
    (hyb : ∀ i, (yb i : S.KY) = S.s i / S.s b) (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X)
    (hY : ∀ i, ym.ρ (yb i) ∈ ch.A) (hT : ∀ l, ym.T l ∈ ch.A)
    (hloc : ∀ h : ch.A, ∀ q : Ideal ch.A, q.IsPrime → (∏ i, ch.xA i ^ ch.C.α i) ∉ q →
      ∃ G' ∈ (coordinateEvalHom Λ p t ym b yb ch.A hY hT).range, G' ∉ q ∧ G' * h ∈ (coordinateEvalHom Λ p t ym b yb ch.A hY hT).range) :
    ∃ a' : ℕ, CokernelBoundOnChart Λ p s t ym b a' ch := by
  classical
  haveI := ch.C.noeth
  set ι := ch.fch.ι
  let Lt : Fin (e + m) → ch.S := fun i => quotientSurjInv (ι (algebraMap Λ ch.A (Fin.append s t i)))
  let Yt : Fin S.N → ch.S := fun i => quotientSurjInv (ι ⟨ym.ρ (yb (b.succAbove i)), hY _⟩)
  let Tt : Fin j → ch.S := fun l => quotientSurjInv (ι ⟨ym.T l, hT l⟩)
  set ct := Fin.append Lt (Fin.append Yt Tt) with hct_def
  set N := derivSpanSubmodule (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) ct
  have hFF : derivVector (ch.C.definingEquation p) (ch.C.logDerivation Fact.out) (ch.C.definingEquation p) ∈ N := Submodule.subset_span (Set.mem_insert _ _)
  set w : ch.S ⧸ Ideal.span {ch.C.definingEquation p} := Ideal.Quotient.mk _ ch.C.monomial
  have hct : ∀ k, PowSmulDerivMem (D := ch.C.logDerivation Fact.out) N w 0 (Ideal.Quotient.mk _ (ct k)) := fun k =>
    powSmulDerivMem_mk_of_smul_mem hFF (ct k) (by rw [pow_zero, one_smul]; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
  have hsep := iInf_pow_smul_eq_bot_of_mem_jacobson (N := N) (n := ch.n) ((p : ℕ) : ch.S ⧸ Ideal.span {ch.C.definingEquation p})
    (by simpa using mk_mem_jacobson_bot_of_isAdicComplete ch.C.complete (natCast_mem_span_natCast_prod_coordMap_pow ch.C) (Ideal.span {ch.C.definingEquation p}))
  let φY := coordinateEvalHom Λ p t ym b yb ch.A hY hT
  let ψP : MvPolynomial (Fin S.N ⊕ Fin j) Λ →+* ch.S ⧸ Ideal.span {ch.C.definingEquation p} := ι.comp φY.toRingHom
  have hΛ : ∀ l : Λ, PowSmulDerivMem (D := ch.C.logDerivation Fact.out) N w 0 (ψP (MvPolynomial.C l)) := by
    intro l
    have e1 : ψP (MvPolynomial.C l) = (ι.comp (algebraMap Λ ch.A)) l := by
      simp [ψP, φY, coordinateEvalHom, MvPolynomial.aeval_C]
    rw [e1]
    refine powSmulDerivMem_zero_of_isPAdicPBasisPair hFF p (Fact.out : p.Prime).pos (Fin.append s t) (isPBasisPair_append_of_frobeniusLiftBase hB) _ w (fun i => ?_) hsep l
    have := hct (Fin.castAdd _ i)
    rw [hct_def, Fin.append_left, mk_quotientSurjInv] at this
    exact this
  have hX : ∀ v, PowSmulDerivMem (D := ch.C.logDerivation Fact.out) N w 0 (ψP (MvPolynomial.X v)) := by
    rintro (i | l)
    · have e1 : ψP (MvPolynomial.X (Sum.inl i)) = ι ⟨ym.ρ (yb (b.succAbove i)), hY _⟩ := by
        simp [ψP, φY, coordinateEvalHom, MvPolynomial.aeval_X]
      rw [e1]
      have := hct (Fin.natAdd _ (Fin.castAdd _ i))
      rw [hct_def, Fin.append_right, Fin.append_left, mk_quotientSurjInv] at this
      exact this
    · have e1 : ψP (MvPolynomial.X (Sum.inr l)) = ι ⟨ym.T l, hT l⟩ := by
        simp [ψP, φY, coordinateEvalHom, MvPolynomial.aeval_X]
      rw [e1]
      have := hct (Fin.natAdd _ (Fin.natAdd _ l))
      rw [hct_def, Fin.append_right, Fin.append_right, mk_quotientSurjInv] at this
      exact this
  obtain ⟨gs, hgs⟩ := (Subalgebra.fg_top ch.A).2 ch.chart.1
  have hgen : Subring.closure ((φY.range.toSubring : Set ch.A) ∪ (gs : Set ch.A)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have ha : a ∈ Algebra.adjoin Λ (gs : Set ch.A) := hgs ▸ Algebra.mem_top
    rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at ha
    refine Subring.closure_mono (Set.union_subset_union ?_ le_rfl) ha
    rintro _ ⟨l, rfl⟩
    exact ⟨MvPolynomial.C l, by simp [φY, coordinateEvalHom, MvPolynomial.aeval_C]⟩
  obtain ⟨a', ha'⟩ := exists_pow_monomial_smul_mem_of_subring ch.C ch.fch N hFF φY.range.toSubring
    (by rintro z ⟨P, rfl⟩; exact powSmulDerivMem_zero_of_mvPolynomial hFF ψP w hΛ hX P)
    (∏ i, ch.xA i ^ ch.C.α i) (toQuotient_prod_coordinate_pow ch) gs hgen
    (fun h _ q hq hϖ => by
      obtain ⟨G', hG', hG'q, hGh⟩ := hloc h q hq hϖ
      exact ⟨G', hG', hG'q, hGh⟩)
  refine ⟨a', Lt, Yt, Tt, fun i => mk_quotientSurjInv _, fun i => ⟨yb (b.succAbove i), hyb _, hY _, mk_quotientSurjInv _⟩,
    fun l => ⟨hT l, mk_quotientSurjInv _⟩, ha'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
