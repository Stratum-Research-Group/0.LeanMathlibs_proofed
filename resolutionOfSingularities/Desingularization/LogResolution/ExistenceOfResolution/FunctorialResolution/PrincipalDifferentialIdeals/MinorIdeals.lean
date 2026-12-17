import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.SaturatingMultipliers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.MinorIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

section
variable {V : Scheme.{u}} (I : V.IdealSheafData) (x : V)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_affineOpen_le_of_mem_of_mem {W1 W2 : V.Opens} (h1 : x ∈ W1) (h2 : x ∈ W2) :
    ∃ W0 : V.affineOpens, x ∈ W0.1 ∧ W0.1 ≤ W1 ∧ W0.1 ≤ W2 := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWW⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ W1 ⊓ W2 from ⟨h1, h2⟩) (W1 ⊓ W2).2
  exact ⟨⟨W, hW⟩, hxW, fun y hy => (hWW hy).1, fun y hy => (hWW hy).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.map_mem_ideal_of_le {W0 W1 : V.affineOpens} (h : W0.1 ≤ W1.1) {s : Γ(V, W1.1)} (hs : s ∈ I.ideal W1) :
    V.presheaf.map (homOfLE h).op s ∈ I.ideal W0 := by
  rw [← I.map_ideal h]
  exact Ideal.mem_map_of_mem _ hs

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkIdeal : Ideal (V.presheaf.stalk x) where
  carrier := {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x a}
  zero_mem' := by
    obtain ⟨W0, hx0, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_affineOpen_le_of_mem_of_mem x (show x ∈ (⊤ : V.Opens) from trivial) (show x ∈ (⊤ : V.Opens) from trivial)
    exact ⟨W0, hx0, 0, Ideal.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro a b ⟨W1, hx1, s, hs, rfl⟩ ⟨W2, hx2, s', hs', rfl⟩
    obtain ⟨W0, hx0, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_affineOpen_le_of_mem_of_mem x hx1 hx2
    refine ⟨W0, hx0, V.presheaf.map (homOfLE h1).op s + V.presheaf.map (homOfLE h2).op s',
      Ideal.add_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.map_mem_ideal_of_le I h1 hs) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.map_mem_ideal_of_le I h2 hs'), ?_⟩
    rw [map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE]
  smul_mem' := by
    rintro r a ⟨W1, hx1, s, hs, rfl⟩
    obtain ⟨Ur, hxr, sr, rfl⟩ := V.presheaf.exists_germ_eq r
    obtain ⟨W0, hx0, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_affineOpen_le_of_mem_of_mem x hxr hx1
    refine ⟨W0, hx0, V.presheaf.map (homOfLE h1).op sr * V.presheaf.map (homOfLE h2).op s,
      Ideal.mul_mem_left _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.map_mem_ideal_of_le I h2 hs), ?_⟩
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.germ_map_homOfLE, smul_eq_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.mem_stalkIdeal_iff {a : V.presheaf.stalk x} : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkIdeal I x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x a := Iff.rfl

end

section
variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.adjugate_mulVec_apply_eq_cramer {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (b : Fin (m + 1) → R) (i : Fin (m + 1)) :
    Matrix.mulVec A.adjugate b i = (-1) ^ (i : ℕ) *
      (Matrix.of fun a (c : Fin (m + 1)) => Fin.cases (motive := fun _ => R) (b a) (fun c' => A a (i.succAbove c')) c).det := by
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_succ_column _ i, Matrix.det_succ_column_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (A.updateCol i b).submatrix a.succAbove i.succAbove = A.submatrix a.succAbove i.succAbove := by
    ext r c
    simp
  have e2 : (Matrix.of fun a (c : Fin (m + 1)) => Fin.cases (motive := fun _ => R) (b a) (fun c' => A a (i.succAbove c')) c).submatrix
      a.succAbove Fin.succ = A.submatrix a.succAbove i.succAbove := by
    ext r c
    simp
  rw [e1, e2]
  simp only [Matrix.updateCol_self, Matrix.of_apply, Fin.cases_zero]
  rw [pow_add]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.adjugate_mulVec_mem_minorIdeal {M n : ℕ} (m h N : ℕ) (AA : Matrix (Fin M) (Fin n) R) (gv : Fin M → R) (τ : R)
    (f0 : Fin (m + 1) → Fin M) (J : Fin (m + 1) → Fin n) (hf : StrictMono f0) (hJ : StrictMono J) (i : Fin (m + 1)) :
    Matrix.mulVec (AA.submatrix f0 J).adjugate (fun a => gv (f0 a)) i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal m h N AA gv τ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.adjugate_mulVec_apply_eq_cramer]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨f0, J ∘ i.succAbove, hf,
    hJ.comp (Fin.strictMono_succAbove i), rfl⟩))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.MinorIdeals
