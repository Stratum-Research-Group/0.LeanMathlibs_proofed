import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.QuasiSeparatedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.UniformPowers
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_pow_mul_mem_of_basicOpen {W : Scheme.{u}} (I : W.IdealSheafData) (A : W.affineOpens) (r x : Γ(W, A.1))
    (hx : W.presheaf.map (homOfLE (W.basicOpen_le r)).op x ∈ I.ideal (W.affineBasicOpen r)) :
    ∃ k : ℕ, r ^ k * x ∈ I.ideal A := by
  have := A.2.isLocalization_basicOpen r
  rw [← I.map_ideal (U := W.affineBasicOpen r) (V := A) (W.basicOpen_le r)] at hx
  obtain ⟨m, ⟨k, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r) Γ(W, W.basicOpen r) _ x).mp hx
  exact ⟨k, hm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_uniform_power {W : Scheme.{u}} (I : W.IdealSheafData) (V : W.Opens) (hV : IsCompact (V : Set W))
    (r s0 : Γ(W, V))
    (hloc : ∀ (D : W.affineOpens) (hD : D.1 ≤ W.basicOpen r),
      W.presheaf.map (homOfLE (hD.trans (W.basicOpen_le r))).op s0 ∈ I.ideal D) :
    ∃ M : ℕ, r ^ M * s0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V := by
  have key : ∀ z : V, ∃ A : W.affineOpens, (z : W) ∈ A.1 ∧ ∃ hAV : A.1 ≤ V, ∃ k : ℕ,
      W.presheaf.map (homOfLE hAV).op (r ^ k * s0) ∈ I.ideal A := by
    intro z
    obtain ⟨A, hzA, hAV, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (U := V) (V := V) (z : W) z.2 z.2
    refine ⟨A, hzA, hAV, ?_⟩
    set rA := W.presheaf.map (homOfLE hAV).op r
    have hle : W.basicOpen rA ≤ W.basicOpen r := by
      rw [Scheme.basicOpen_res]
      exact inf_le_right
    obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_pow_mul_mem_of_basicOpen I A rA (W.presheaf.map (homOfLE hAV).op s0) (by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
      exact hloc (W.affineBasicOpen rA) hle)
    refine ⟨k, ?_⟩
    rw [map_mul, map_pow]
    exact hk
  choose A hzA hAV k hk using key
  obtain ⟨F, hF⟩ := hV.elim_finite_subcover (fun z : V => (A z : Set W)) (fun z => (A z).1.isOpen)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzA ⟨z, hz⟩⟩)
  refine ⟨F.sup k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_idealSections_of_local I _ fun z hz => ?_⟩
  obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hF hz)
  refine ⟨A i, hzi, hAV i, ?_⟩
  have hki : k i ≤ F.sup k := Finset.le_sup hi
  rw [← Nat.sub_add_cancel hki, pow_add, mul_assoc, map_mul]
  exact Ideal.mul_mem_left _ _ (hk i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.UniformPowers
