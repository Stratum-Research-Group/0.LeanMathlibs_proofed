import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.DerivationsAtZero.Derivation
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {p : ℕ}

theorem exists_derivation (hMin : KummerExtension.minimalPolynomial (k := k) w p) (hFin : KummerExtension.degree (k := k) w p) : ExistsDerivation (k := k) w p := by
  intro K K' b hb hK hK'
  classical
  have hmemK' : ∀ y : Ω, y ∈ K' ↔ y ∈ KummerExtension.extension K b := fun y => by rw [hK']
  have hp2 : 1 < p := hK.prime.one_lt
  have P0 : KummerExtension.IsKummerPair w K b 0 1 := ⟨K.zero_mem, K.one_mem, one_ne_zero, by simpa using hb⟩
  have hrep : ∀ s : Finset Ω, (∀ y ∈ s, y ∈ KummerExtension.extension K b ∧ w y ≤ 1) →
      ∃ h c, KummerExtension.IsKummerPair w K b h c ∧ ∀ y ∈ s, ∃ f : K[X], HasIntegralCoeffs w f ∧ representative w p K b y h c f := by
    intro s hs
    obtain ⟨h, c, P, -, -, H⟩ := hFin p K b hK s hs 0 1 P0
    exact ⟨h, c, P, fun y hy => let ⟨f, h1, h2, h3⟩ := H y hy; ⟨f, h1, P, h2, h3⟩⟩
  have hin : ∀ x : IsAdmissibleExtension w K', ((x : K') : Ω) ∈ KummerExtension.extension K b ∧ w ((x : K') : Ω) ≤ 1 :=
    fun x => ⟨(hmemK' _).1 x.1.2, x.2⟩
  have hmem : ∀ x : IsAdmissibleExtension w K', derivationAtZero w p K b ((x : K') : Ω) ∈ K' := by
    intro x
    obtain ⟨h, c, P, H⟩ := hrep {((x : K') : Ω)} (by
      intro y hy; rw [Finset.mem_singleton.1 hy]; exact hin x)
    obtain ⟨f, -, R⟩ := H _ (Finset.mem_singleton_self _)
    rw [derivation_eq hMin hK R]; exact (hmemK' _).2 (valuation_mem P f)
  let F : IsAdmissibleExtension w K' → K' := fun x => ⟨derivationAtZero w p K b ((x : K') : Ω), hmem x⟩
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    obtain ⟨h, c, P, H⟩ := hrep {((x : K') : Ω), ((y : K') : Ω)} (by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hin x
      · rw [Finset.mem_singleton.1 ht]; exact hin y)
    obtain ⟨fx, -, Rx⟩ := H _ (Finset.mem_insert_self _ _)
    obtain ⟨fy, -, Ry⟩ := H _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have Rxy : representative w p K b (((x : K') : Ω) + ((y : K') : Ω)) h c (fx + fy) :=
      ⟨P, (natDegree_add_le _ _).trans_lt (max_lt Rx.2.1 Ry.2.1), by rw [map_add, Rx.2.2, Ry.2.2]⟩
    apply Subtype.ext
    change derivationAtZero w p K b (((x : K') : Ω) + ((y : K') : Ω)) = derivationAtZero w p K b _ + derivationAtZero w p K b _
    rw [derivation_eq hMin hK Rxy, derivation_eq hMin hK Rx, derivation_eq hMin hK Ry]
    unfold valuation
    rw [derivative_add, map_add, add_div]
  refine ⟨AddMonoidHom.mk' (fun x => Submodule.Quotient.mk (F x)) (fun x y => by rw [hadd]; rfl), ?_, ?_, ?_⟩
  · intro x y
    change Submodule.Quotient.mk (F (x * y)) = x • Submodule.Quotient.mk (F y) + y • Submodule.Quotient.mk (F x)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    obtain ⟨h, c, P, H⟩ := hrep {((x : K') : Ω), ((y : K') : Ω), (((x * y : IsAdmissibleExtension w K') : K') : Ω)} (by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hin x
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hin y
      · rw [Finset.mem_singleton.1 ht]; exact hin (x * y))
    obtain ⟨fx, hfx, Rx⟩ := H _ (Finset.mem_insert_self _ _)
    obtain ⟨fy, hfy, Ry⟩ := H _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨fxy, -, Rxy⟩ := H _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact leibniz_defect_eq hMin hK hfx hfy Rx Ry Rxy
  · intro x hx
    have R : representative w p K b ((x : K') : Ω) 0 1 (C ⟨_, hx⟩ : K[X]) := ⟨P0, by rw [natDegree_C]; omega, by rw [aeval_C]; rfl⟩
    have h0 : F x = 0 := by
      apply Subtype.ext
      change derivationAtZero w p K b _ = 0
      rw [derivation_eq hMin hK R]
      simp [valuation]
    change Submodule.Quotient.mk (F x) = 0
    rw [h0, Submodule.Quotient.mk_zero]
  · intro x hx
    have R : representative w p K b ((x : K') : Ω) 0 1 (X : K[X]) := ⟨P0, by rw [natDegree_X]; exact hp2, by rw [aeval_X, hx]; simp⟩
    have h1 : F x = 1 := by
      apply Subtype.ext
      change derivationAtZero w p K b _ = 1
      rw [derivation_eq hMin hK R]
      simp [valuation]
    change Submodule.Quotient.mk (F x) = _
    rw [h1]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction
