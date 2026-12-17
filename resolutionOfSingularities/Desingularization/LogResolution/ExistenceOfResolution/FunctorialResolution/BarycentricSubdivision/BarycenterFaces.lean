import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Atoms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.BarycenterFaces
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_mul_hom_iff (v w : M →* Multiplicative ℕ) (m : M) :
    m ∈ MonoidHom.mker (v * w) ↔ m ∈ MonoidHom.mker v ∧ m ∈ MonoidHom.mker w := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom, Nat.add_eq_zero_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_prod_iff (s : Finset (M →* Multiplicative ℕ)) (m : M) :
    m ∈ MonoidHom.mker (∏ a ∈ s, a) ↔ ∀ a ∈ s, m ∈ MonoidHom.mker a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MonoidHom.mem_mker]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_mul_hom_iff, ih, Finset.forall_mem_insert]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_of_atoms {S : Finset M} (hS : Submonoid.closure (S : Set M) = ⊤) :
    ∀ (n : ℕ) (u : M →* Multiplicative ℕ), (∑ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u g) = n → ∀ m : M,
      (∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a → (∃ w, u = a * w) → m ∈ MonoidHom.mker a) → m ∈ MonoidHom.mker u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hn m h
  by_cases hu1 : u = 1
  · subst hu1
    exact MonoidHom.mem_mker.2 rfl
  by_cases hat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom u
  · exact h u hat ⟨1, (mul_one u).symm⟩
  have hex : ∃ v w : M →* Multiplicative ℕ, u = v * w ∧ v ≠ 1 ∧ w ≠ 1 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom at hat
    push Not at hat
    obtain ⟨v, w, h1, h2, h3⟩ := hat hu1
    exact ⟨v, w, h1, h2, h3⟩
  obtain ⟨v, w, huvw, hv, hw⟩ := hex
  have hsz : ∀ x : M →* Multiplicative ℕ, x ≠ 1 → 0 < ∑ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight x g := by
    intro x hx
    by_contra h0
    push Not at h0
    have h0' := Nat.le_zero.1 h0
    rw [Finset.sum_eq_zero_iff] at h0'
    exact hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.hom_ext_of_weight_on_generators hS fun g hg => by rw [h0' g hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one_hom])
  have hsum : (∑ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u g) = (∑ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v g) + ∑ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [huvw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom]
  have hv' := hsz v hv
  have hw' := hsz w hw
  have mv : m ∈ MonoidHom.mker v := ih _ (by omega) v rfl m fun a ha ⟨w', hw''⟩ =>
    h a ha ⟨w' * w, by rw [huvw, hw'', mul_assoc]⟩
  have mw : m ∈ MonoidHom.mker w := ih _ (by omega) w rfl m fun a ha ⟨w', hw''⟩ =>
    h a ha ⟨v * w', by rw [huvw, hw'', mul_left_comm]⟩
  rw [huvw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_mul_hom_iff]
  exact ⟨mv, mw⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter_is_face_witness : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.BarycenterIsFaceWitness.{u} := by
  intro M _ hM F hF _
  obtain ⟨u, hu⟩ := hF
  obtain ⟨S, hS⟩ := Monoid.isMulFG_iff.1 hM.2.2.1
  have hT : {a : M →* Multiplicative ℕ | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a ∧ F ≤ MonoidHom.mker a}.Finite :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atoms_finite hM.2.2.1).subset fun a h => h.1
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter F = ∏ a ∈ hT.toFinset, a := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter
    exact finprod_mem_eq_finite_toFinset_prod _ hT
  ext m
  rw [hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_prod_iff]
  constructor
  · intro h
    rw [← hu]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_of_atoms hS _ u rfl m fun a ha ⟨w, hw⟩ => h a ?_
    rw [Set.Finite.mem_toFinset]
    refine ⟨ha, ?_⟩
    rw [← hu]
    intro x hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero] at hx ⊢
    rw [hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom] at hx
    omega
  · intro hm a ha
    rw [Set.Finite.mem_toFinset] at ha
    exact ha.2 hm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.BarycenterFaces
