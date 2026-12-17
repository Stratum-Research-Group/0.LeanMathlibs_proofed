import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominatorOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.FirstCenterGeneratorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.SecondCenterGeneratorMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace HomogeneousDenominators

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ}

def IsHomogeneousFraction (G : TorusGrading k L j) (baseAlgebra : Subalgebra k L) (Mo : Set L) (x : L) (l' : Fin j → ℤ) : Prop :=
  ∃ a ∈ baseAlgebra, ∃ s ∈ baseAlgebra, s ∈ Mo ∧ x = a / s ∧ ∃ ls, a ∈ G.pc (l' + ls) ∧ s ∈ G.pc ls

theorem isHomogeneousFraction_div {G : TorusGrading k L j} {baseAlgebra : Subalgebra k L} {Mo : Set L}
    (hMmul : ∀ a ∈ Mo, ∀ b ∈ Mo, a * b ∈ Mo) (hM0 : ∀ a ∈ Mo, a ≠ 0) {x y : L} {l' ls : Fin j → ℤ}
    (hx : IsHomogeneousFraction G baseAlgebra Mo x (l' + ls)) (hy : IsHomogeneousFraction G baseAlgebra Mo y ls) (hyM : y ∈ Mo) : IsHomogeneousFraction G baseAlgebra Mo (x / y) l' := by
  obtain ⟨a, ha, s, hs, hsM, rfl, l1, ha1, hs1⟩ := hx
  obtain ⟨a', ha', s', hs', hs'M, rfl, l2, ha2, hs2⟩ := hy
  have ha'M : a' ∈ Mo := by
    have := hMmul _ hyM _ hs'M
    rwa [div_mul_cancel₀ a' (hM0 s' hs'M)] at this
  refine ⟨a * s', baseAlgebra.mul_mem ha hs', s * a', baseAlgebra.mul_mem hs ha', hMmul _ hsM _ ha'M,
    div_div_div_eq a s a' s', ls + l1 + l2, ?_, ?_⟩
  · have := G.mul _ _ _ _ ha1 hs2
    rwa [show l' + ls + l1 + l2 = l' + (ls + l1 + l2) by abel] at this
  · have := G.mul _ _ _ _ hs1 ha2
    rwa [show l1 + (ls + l2) = ls + l1 + l2 by abel] at this

theorem mul_mem_iSup_piece_inf (G : TorusGrading k L j) {A : Subalgebra k L} {x y : L}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) (hy : y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) :
    x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := by
  induction hx using Submodule.iSup_induction' with
  | mem l a ha =>
    induction hy using Submodule.iSup_induction' with
    | mem l' b hb =>
      exact Submodule.mem_iSup_of_mem (l + l') ⟨G.mul _ _ _ _ ha.1 hb.1, A.mul_mem ha.2 hb.2⟩
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb

theorem isHomogeneous_adjoin_of_mem_iSup_piece (G : TorusGrading k L j) (S : Set L)
    (hS : ∀ s ∈ S, s ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S)) :
    G.IsHomogeneous (Algebra.adjoin k S) := by
  suffices key : ∀ x, x ∈ Algebra.adjoin k S → x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S) from
    fun x hx => key x hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem s hs => exact hS s hs
  | algebraMap r =>
    refine Submodule.mem_iSup_of_mem 0 ⟨?_, Subalgebra.algebraMap_mem _ r⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem r G.one
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem_iSup_piece_inf G ha hb

theorem mem_iSup_piece_inf_of_le (G : TorusGrading k L j) {A B : Subalgebra k L} (h : A ≤ B) {x : L}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B :=
  (iSup_mono fun l => inf_le_inf_left (G.pc l) (show Subalgebra.toSubmodule A ≤ Subalgebra.toSubmodule B from
    fun _ hy => h hy)) hx

theorem mem_iSup_piece_of_mem_iSup_piece_inf (G : TorusGrading k L j) {A : Subalgebra k L} {x : L}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) : x ∈ ⨆ l, G.pc l :=
  (iSup_mono fun l => (inf_le_left : G.pc l ⊓ Subalgebra.toSubmodule A ≤ G.pc l)) hx

theorem mul_mem_iSup_piece_of_mem_piece (G : TorusGrading k L j) {y z : L} {e : Fin j → ℤ} (hy : y ∈ ⨆ l, G.pc l) (hz : z ∈ G.pc e) :
    y * z ∈ ⨆ l, G.pc l := by
  induction hy using Submodule.iSup_induction' with
  | mem l a ha => exact Submodule.mem_iSup_of_mem (l + e) (G.mul _ _ _ _ ha hz)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}

theorem isHomogeneousFraction_of_mem_spec_normalizedBlowup (hG : NormalizationIsHomogeneous k) (hS : GradedNormalizedBlowupDenominator k) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') {Ag R1 baseAlgebra : Subalgebra k K'}
    {S : Set K'} {g : K'} {Mo : Set K'} (hAg : IsIntegrallyClosedIn k Ag) (hInv : X'.F.G.IsHomogeneous Ag) (hSA : S ⊆ Ag)
    (hShom : ∀ s ∈ S, ∃ d, s ∈ X'.F.G.pc d) (hg : g ∈ S) (hg0 : g ≠ 0)
    (hR1 : R1 ∈ spec (normalization (Algebra.adjoin k ((Ag : Set K') ∪ (fun f => f / g) '' S))))
    (hMmul : ∀ a ∈ Mo, ∀ b ∈ Mo, a * b ∈ Mo) (hM0 : ∀ a ∈ Mo, a ≠ 0)
    (hyM : ∀ y ∈ Ag, ∀ m : ℕ, IsUnitIn R1 (y / g ^ m) → y ∈ Mo)
    (hAgD : ∀ x ∈ Ag, ∀ l', x ∈ X'.F.G.pc l' → IsHomogeneousFraction X'.F.G baseAlgebra Mo x l') :
    ∀ h ∈ R1, ∀ l', h ∈ X'.F.G.pc l' → IsHomogeneousFraction X'.F.G baseAlgebra Mo h l' := by
  have hgA : g ∈ Ag := hSA hg
  have hAgA : Ag ≤ Algebra.adjoin k ((Ag : Set K') ∪ (fun f => f / g) '' S) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAS : Algebra.adjoin k ((Ag : Set K') ∪ (fun f => f / g) '' S) ≤ AwaySubalgebra.awaySubalgebra Ag g hgA := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by rw [pow_one, div_mul_cancel₀ f hg0]; exact hSA hf⟩
  obtain ⟨e, he⟩ := hShom g hg
  have hAinv : X'.F.G.IsHomogeneous (Algebra.adjoin k ((Ag : Set K') ∪ (fun f => f / g) '' S)) := by
    refine isHomogeneous_adjoin_of_mem_iSup_piece _ _ ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact mem_iSup_piece_inf_of_le _ hAgA (hInv hx)
    · obtain ⟨d, hd⟩ := hShom f hf
      refine Submodule.mem_iSup_of_mem (d + -e) ⟨?_, Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)⟩
      show f / g ∈ _
      rw [div_eq_mul_inv]; exact X'.F.G.mul _ _ _ _ hd (X'.F.G.inv _ _ he)
  have hint : ∀ x : K', IsIntegral (Algebra.adjoin k ((Ag : Set K') ∪ (fun f => f / g) '' S)) x →
      x ∈ ⨆ d, X'.F.G.pc d := by
    intro x hx
    obtain ⟨m, hm⟩ := AwaySubalgebra.mem_awaySubalgebra_of_isIntegral hgA hAg hAgA hAS hx
    have h2 := mul_mem_iSup_piece_of_mem_piece X'.F.G (mem_iSup_piece_of_mem_iSup_piece_inf X'.F.G (hInv hm)) (X'.F.G.inv _ _ (TrivialSeminorm.pow_mem_piece X'.F.G he m))
    rwa [mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hg0), mul_one] at h2
  have hN := hG K K' F₀ X' _ hAinv hint
  intro h hh l' hl'
  obtain ⟨x, hx, y, hy, ls, m, hxd, hyd, rfl, hu⟩ :=
    hS K' X'.F.G Ag R1 S g hAg hInv hSA hShom hg hg0 hN hR1 h hh l' hl'
  exact isHomogeneousFraction_div hMmul hM0 (hAgD x hx _ hxd) (hAgD y hy _ hyd) (hyM y hy m hu)

end

theorem ne_zero_of_isUnitIn_div {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} {y z : L}
    (hu : IsUnitIn R (y / z)) : y ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])

theorem mul_div_cancel_of_ne_zero {L : Type u} [Field L] {i g : L} (hi : i ≠ 0) : i * (g / i) = g := by
  field_simp

end HomogeneousDenominators

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
