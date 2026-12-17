import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat (p : ℕ) [Fact p.Prime] {V : Scheme.{u}}
    (str : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Flat str] (v : V) :
    ((p : ℕ) : V.presheaf.stalk v) ≠ 0 := by
  intro h0
  have hinj : Function.Injective (str.stalkMap v).hom := by
    algebraize [(str.stalkMap v).hom]
    have : Module.FaithfullyFlat _ (V.presheaf.stalk v) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap str v)
        (str.toLRSHom.prop v)
    exact ‹RingHom.FaithfullyFlat _›.injective
  let R := CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  let y : Spec R := str.base v
  have hyP : y.asIdeal.IsPrime := y.2
  let _ : Algebra R ((Spec R).presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have h1 : ((p : ℕ) : (Spec R).presheaf.stalk y) ≠ 0 := by
    rw [← map_natCast (algebraMap R ((Spec R).presheaf.stalk y))]
    intro h
    have := IsLocalization.injective ((Spec R).presheaf.stalk y)
      y.asIdeal.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm)
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ≠ 0) this
  apply h1
  apply hinj
  rw [map_natCast, map_zero]
  exact h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_dense_iso {V W : Scheme.{u}} (ν : W ⟶ V) (n : ℕ)
    (hV : ∀ v : V, ((n : ℕ) : V.presheaf.stalk v) ≠ 0) (D : W.Opens) (hD : Dense (D : Set W))
    (hiso : ∀ w ∈ D, IsIso (ν.stalkMap w)) (w : W) : ((n : ℕ) : W.presheaf.stalk w) ≠ 0 := by
  intro h0
  have h1 : W.presheaf.germ ⊤ w trivial (n : Γ(W, ⊤)) = W.presheaf.germ ⊤ w trivial 0 := by
    rw [map_natCast, map_zero]; exact h0
  obtain ⟨O, hwO, iU, iV, hO⟩ := TopCat.Presheaf.germ_eq W.presheaf w
    (show w ∈ (⊤ : W.Opens) from trivial) (show w ∈ (⊤ : W.Opens) from trivial) _ _ h1
  obtain ⟨w0, hw0O, hw0D⟩ := hD.inter_open_nonempty O O.isOpen ⟨w, hwO⟩
  have h2 : ((n : ℕ) : W.presheaf.stalk w0) = 0 := by
    have := congrArg (W.presheaf.germ O w0 hw0O) hO
    simp only [map_natCast, map_zero] at this
    exact this
  have := hiso w0 hw0D
  apply hV (ν.base w0)
  apply (ConcreteCategory.bijective_of_isIso (ν.stalkMap w0)).1
  rw [map_natCast, map_zero]
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
