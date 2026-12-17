import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradedMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) :
    IsAffineHom q ∧ Function.Surjective q.base := by
  refine ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) h.1.1.flip inferInstance, ?_⟩
  have hsurj : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) h.1.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p Er.r0 Er.r0_pos).2
  exact hsurj.surj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.le_of_preimage_le_of_surjective {X Y : Scheme.{u}} {q : Y ⟶ X} (hs : Function.Surjective q.base) {A B : X.Opens}
    (h : q ⁻¹ᵁ B ≤ q ⁻¹ᵁ A) : B ≤ A := by
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  exact h hx

section
variable (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X : Scheme.{u}} (q : Er.EE ⟶ X)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (g : Γ(X, A.1)) (a : ℕ) (b : ℤ) :
    Γ(Er.EE, U.1) :=
  Er.EE.presheaf.map (homOfLE hA.le).op (q.app A.1 g) *
    Er.EE.presheaf.map (homOfLE le_top).op (Er.T' ^ a * ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mem_weight {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (g : Γ(X, A.1)) (a : ℕ) (b : ℤ)
    (l : ℤ) (hl : (a : ℤ) - (Er.r0 : ℤ) * b = l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g a b ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U l :=
  AddSubgroup.subset_closure ⟨A, hA, g, a, b, hl, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_map (hs : Function.Surjective q.base) {U V : Er.EE.affineOpens} {A B : X.affineOpens}
    (hA : U.1 = q ⁻¹ᵁ A.1) (hB : V.1 = q ⁻¹ᵁ B.1) (h : V.1 ≤ U.1) (g : Γ(X, A.1)) (a : ℕ) (b : ℤ) :
    ∃ hBA : B.1 ≤ A.1, Er.EE.presheaf.map (homOfLE h).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g a b) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hB (X.presheaf.map (homOfLE hBA).op g) a b := by
  have hBA : B.1 ≤ A.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.le_of_preimage_le_of_surjective hs (by rw [← hA, ← hB]; exact h)
  refine ⟨hBA, ?_⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection]
  rw [map_mul]
  congr 1
  · change ((q.appLE A.1 U.1 hA.le ≫ Er.EE.presheaf.map (homOfLE h).op).hom g) =
      ((X.presheaf.map (homOfLE hBA).op ≫ q.appLE B.1 V.1 hB.le).hom g)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_map_homOfLE _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.map_mem_weight (hs : Function.Surjective q.base) {U V : Er.EE.affineOpens}
    (hV : V ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St) (h : V.1 ≤ U.1) (l : ℤ) (s : Γ(Er.EE, U.1)) (hsl : s ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U l) :
    Er.EE.presheaf.map (homOfLE h).op s ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt V l := by
  obtain ⟨B, hB⟩ := hV
  induction hsl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨A0, hA0, g, a, b, hab, rfl⟩ := hx
    obtain ⟨hBA, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_map Er q hs hA0 hB h g a b
    change Er.EE.presheaf.map (homOfLE h).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA0 g a b) ∈ _
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mem_weight Er q hB _ a b l hab
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

end

section
variable (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X : Scheme.{u}} (q : Er.EE ⟶ X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_base_eq (hs : Function.Surjective q.base) {U : Er.EE.affineOpens} {A B : X.affineOpens}
    (hA : U.1 = q ⁻¹ᵁ A.1) (hB : U.1 = q ⁻¹ᵁ B.1) (g : Γ(X, A.1)) (a : ℕ) (b : ℤ) :
    ∃ hBA : B.1 ≤ A.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g a b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hB (X.presheaf.map (homOfLE hBA).op g) a b := by
  obtain ⟨hBA, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_map Er q hs hA hB le_rfl g a b
  refine ⟨hBA, ?_⟩
  have hid : ∀ x : Γ(Er.EE, U.1), Er.EE.presheaf.map (homOfLE (le_refl U.1)).op x = x := fun x => by
    show (Er.EE.presheaf.map (𝟙 _)) x = x
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [← e, hid]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mul {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (g1 g2 : Γ(X, A.1))
    (a1 a2 : ℕ) (b1 b2 : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g1 a1 b1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g2 a2 b2 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA (g1 * g2) (a1 + a2) (b1 + b2) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection, map_mul, pow_add, zpow_add, Units.val_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_add {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (g1 g2 : Γ(X, A.1))
    (a : ℕ) (b : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA (g1 + g2) a b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g1 a b + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g2 a b := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection, map_add, add_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_neg {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (g : Γ(X, A.1))
    (a : ℕ) (b : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA (-g) a b = -_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA g a b := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection, map_neg, neg_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_zero {U : Er.EE.affineOpens} {A : X.affineOpens} (hA : U.1 = q ⁻¹ᵁ A.1) (a : ℕ) (b : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA 0 a b = 0 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection, map_zero, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.weight_gradedMonoid (hs : Function.Surjective q.base) {U : Er.EE.affineOpens} (hU : U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St) :
    SetLike.GradedMonoid ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U) := by
  obtain ⟨A, hA⟩ := hU
  refine { one_mem := ?_, mul_mem := ?_ }
  · have h1 : (1 : Γ(Er.EE, U.1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA 1 0 0 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection]
    rw [h1]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mem_weight Er q hA 1 0 0 0 (by simp)
  · intro i j s1 s2 h1 h2
    induction h1 using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨A1, hA1, g1, a1, b1, hab1, rfl⟩ := hx
      induction h2 using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨A2, hA2, g2, a2, b2, hab2, rfl⟩ := hy
        obtain ⟨_, e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_base_eq Er q hs hA1 hA g1 a1 b1
        obtain ⟨_, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_base_eq Er q hs hA2 hA g2 a2 b2
        change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA1 g1 a1 b1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection Er q hA2 g2 a2 b2 ∈ _
        rw [e1, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mul]
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mem_weight Er q hA _ _ _ _ (by push_cast; rw [← hab1, ← hab2]; ring)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | neg y _ hy => rw [neg_mul]; exact neg_mem hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.exists_exponent_decomposition (r0 : ℕ) (hr : 1 ≤ r0) (a : ℕ) (b l : ℤ) (hab : (a : ℤ) - (r0 : ℤ) * b = l) :
    ∃ k : ℕ, a = (l % r0).toNat + r0 * k ∧ b = -(l / r0) + k := by
  have hr' : (0 : ℤ) < r0 := by exact_mod_cast hr
  have he := Int.emod_add_ediv_mul l r0
  have hlt := Int.emod_lt_of_pos l hr'
  have hge := Int.emod_nonneg l hr'.ne'
  have key : (a : ℤ) = l % r0 + r0 * (b + l / r0) := by linear_combination hab - he
  have hm : 0 ≤ b + l / r0 := by
    by_contra hneg
    have hneg' : b + l / r0 < 0 := not_le.mp hneg
    have h1 : (r0 : ℤ) * (b + l / r0) ≤ -(r0 : ℤ) := by nlinarith
    have h2 : (0 : ℤ) ≤ a := by positivity
    linarith
  refine ⟨(b + l / r0).toNat, ?_, ?_⟩
  · have h1 : ((l % r0).toNat : ℤ) = l % r0 := Int.toNat_of_nonneg hge
    have h2 : (((b + l / r0).toNat : ℕ) : ℤ) = b + l / r0 := Int.toNat_of_nonneg hm
    zify; rw [h1, h2]; exact key
  · rw [Int.toNat_of_nonneg hm]; ring

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
