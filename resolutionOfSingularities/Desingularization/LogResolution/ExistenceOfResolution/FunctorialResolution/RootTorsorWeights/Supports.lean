import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.Supports
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.exists_homogeneous_preimage {A B : Type u} [CommRing A] [CommRing B] (𝒜 : ℤ → AddSubgroup A) (ℬ : ℤ → AddSubgroup B)
    (hA : DirectSum.IsInternal 𝒜) (hB : DirectSum.IsInternal ℬ) (ρ : A →+* B)
    (hρ : ∀ l, ∀ a ∈ 𝒜 l, ρ a ∈ ℬ l) (a : A) (i : ℤ) (hai : ρ a ∈ ℬ i) :
    ∃ a' ∈ 𝒜 i, ρ a' = ρ a := by
  classical
  obtain ⟨c, rfl⟩ := hA.2 a
  let f : ∀ l, 𝒜 l →+ ℬ l := fun l =>
    { toFun := fun x => ⟨ρ x, hρ l x x.2⟩
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  have hcoe' : ∀ c' : DirectSum ℤ (fun l => 𝒜 l),
      DirectSum.coeAddMonoidHom ℬ (DirectSum.map f c') = ρ (DirectSum.coeAddMonoidHom 𝒜 c') := by
    intro c'
    induction c' using DirectSum.induction_on with
    | zero => simp
    | of l x => simp [DirectSum.map_of, f]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hcoe := hcoe' c
  have heq : DirectSum.map f c = DirectSum.of (fun l => ℬ l) i ⟨_, hai⟩ := by
    apply hB.1
    rw [hcoe]
    simp
  refine ⟨c i, (c i).2, ?_⟩
  have h2 := congrArg (fun d => ((d i : ℬ i) : B)) heq
  simpa [DirectSum.map_apply, f] using h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.not_mem_support_of_isUnit_germ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (z : X) (hz : z ∈ U.1)
    (s : Γ(X, U.1)) (hs : s ∈ I.ideal U) (hu : IsUnit (X.presheaf.germ U.1 z hz s)) : z ∉ I.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
  intro h
  exact h s hs ((Scheme.mem_basicOpen X s z hz).mpr hu)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.not_mem_support_prod {X : Scheme.{u}} {n : ℕ} (I : Fin n → X.IdealSheafData) (z : X)
    (h : ∀ l, z ∉ (I l).support) : z ∉ (∏ l, I l).support := by
  classical
  have key : ∀ s : Finset (Fin n), z ∉ (∏ l ∈ s, I l).support := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
      intro hz
      have hz' : z ∈ ((⊥ : TopologicalSpace.Closeds X) : Set X) := hz
      simp at hz'
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
      intro hz
      rcases hz with hz | hz
      · exact h a hz
      · exact ih hz
  exact key Finset.univ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.Supports
