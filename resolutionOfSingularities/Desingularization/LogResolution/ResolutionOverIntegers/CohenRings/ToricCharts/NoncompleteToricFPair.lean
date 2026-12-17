import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FrobeniusSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceRetraction
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

def AdicCompletionIsRelativelyPerfect (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (B B' : Type u) [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B'] [IsNoetherianRing B]
    (J : Ideal B), (frobenius B p).Finite → IsAdicComplete (J.map (algebraMap B B')) B' →
    (∀ (n : ℕ) (b' : B'), ∃ b : B, b' - algebraMap B B' b ∈ (J.map (algebraMap B B')) ^ n) →
    (∀ (n : ℕ) (b : B), algebraMap B B' b ∈ (J.map (algebraMap B B')) ^ n → b ∈ J ^ n) →
    IsRelativelyPerfect p B B'

structure NoncompleteToricFPair (p : ℕ) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (S : Type w) [CommRing S] where
  toric : IsToric Q
  χ : Multiplicative Q →* S
  y : Fin c → S
  noeth : IsNoetherianRing S
  ptf : ∀ s : S, (p : S) * s = 0 → s = 0
  ffin : ∃ F : S ⧸ Ideal.span {((p : ℕ) : S)} →+* S ⧸ Ideal.span {((p : ℕ) : S)}, (∀ x, F x = x ^ p) ∧ F.Finite
  flat1 : ∃ φ : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)}, IsToricPolynomialCompatible Q c p χ y φ ∧ φ.Flat
  fe : ∀ n : ℕ, 0 < n → ∃ φ : ToricPolynomialRing (ZMod (p ^ n)) Q c →+* S ⧸ Ideal.span {((p ^ n : ℕ) : S)},
    IsToricPolynomialCompatible Q c (p ^ n) χ y φ ∧ φ.FormallyEtale

namespace AdicCompletionToricPair

theorem formallyEtale_of_subsingleton {A B : Type*} [CommRing A] [CommRing B] [Subsingleton B] (f : A →+* B) :
    f.FormallyEtale := by
  algebraize [f]
  have : IsLocalization (⊤ : Submonoid A) B :=
    { map_units := fun _ => isUnit_of_subsingleton _
      surj := fun _ => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩
      exists_of_eq := fun {_ _} _ => ⟨⟨0, Submonoid.mem_top 0⟩, by simp⟩ }
  exact RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_isLocalization (⊤ : Submonoid A))

theorem frobenius_finite_of_isRelativelyPerfect {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [CharP A p]
    [CharP B p] (hA : (frobenius A p).Finite) (h : IsRelativelyPerfect p A B) : (frobenius B p).Finite := by
  classical
  obtain ⟨ρ, hρ, hbij⟩ := h
  obtain ⟨s, hs⟩ := ToricCompletedBaseChange.exists_finset_mem_frobeniusSpan_of_finite (frobenius A p) hA
  refine ToricCompletedBaseChange.finite_of_forall_mem_frobeniusSpan (frobenius B p) (s.image (algebraMap A B)) fun z => ?_
  have hmap : ∀ a : A, algebraMap A B a ∈
      ToricCompletedBaseChange.frobeniusSpan (frobenius B p) ((s.image (algebraMap A B) : Finset B) : Set B) := by
    intro a
    refine AddSubmonoid.closure_induction
      (motive := fun a _ => algebraMap A B a ∈ ToricCompletedBaseChange.frobeniusSpan (frobenius B p) _) ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy) (hs a)
    rintro _ ⟨α, u, hu, rfl⟩
    have e : algebraMap A B (frobenius A p α * u) =
        frobenius B p (algebraMap A B α) * algebraMap A B u := by
      simp [frobenius_def, map_pow]
    rw [e]
    exact AddSubmonoid.subset_closure ⟨algebraMap A B α, algebraMap A B u,
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hu)), rfl⟩
  obtain ⟨t, rfl⟩ := hbij.2 z
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul b a =>
    rw [hρ b a, ← frobenius_def]
    exact ToricCompletedBaseChange.mul_mem_frobeniusSpan _ _ _ _ (hmap a)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

noncomputable def quotientPowQuotientEquiv (X : Type*) [CommRing X] (p n : ℕ) (hn : 0 < n) :
    (X ⧸ Ideal.span {((p ^ n : ℕ) : X)}) ⧸ Ideal.span {((p : ℕ) : X ⧸ Ideal.span {((p ^ n : ℕ) : X)})} ≃+*
      X ⧸ Ideal.span {((p : ℕ) : X)} :=
  have hle : Ideal.span {((p ^ n : ℕ) : X)} ≤ Ideal.span {((p : ℕ) : X)} := by
    rw [Ideal.span_singleton_le_span_singleton, Nat.cast_pow]
    exact dvd_pow_self _ hn.ne'
  have he : Ideal.span {((p : ℕ) : X ⧸ Ideal.span {((p ^ n : ℕ) : X)})} =
      (Ideal.span {((p : ℕ) : X)}).map (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : X)})) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  (Ideal.quotEquivOfEq he).trans (DoubleQuot.quotQuotEquivQuotOfLE hle)

theorem quotientPowQuotientEquiv_mk (X : Type*) [CommRing X] (p n : ℕ) (hn : 0 < n) (x : X) :
    quotientPowQuotientEquiv X p n hn (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x := by
  simp only [quotientPowQuotientEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk x _

end AdicCompletionToricPair
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
