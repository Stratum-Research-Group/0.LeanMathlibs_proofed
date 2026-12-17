import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.HomogeneousIdealStability
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

variable {W : Scheme.{u}}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (O : W.affineOpens) (A : Ideal Γ(W, O.1)) : Prop := ∀ a ∈ A, ∀ l : ℤ, (c.coaction O a).coeff l ∈ A

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_span_singleton (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (O : W.affineOpens) {m : ℤ} {s : Γ(W, O.1)} (hs : s ∈ c.weight O m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O (Ideal.span {s}) := by
  intro z hz l
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hs' : c.coaction O s = AddMonoidAlgebra.single m s := hs
  rw [map_mul, hs', AddMonoidAlgebra.coeff_mul_single_apply]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_sup (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (O : W.affineOpens) {A B : Ideal Γ(W, O.1)} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O A) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O (A ⊔ B) := by
  intro z hz l
  obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hz
  show c.weightProjection O l (i + j) ∈ _
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (hA i hi l)) (Ideal.mem_sup_right (hB j hj l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.coeff_mul_mem_of_colon (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hc : c.IsAdmissible) {O : W.affineOpens} (hO : O ∈ c.charts) {A B : Ideal Γ(W, O.1)}
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O A) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O B) (x : Γ(W, O.1)) (hx : ∀ a ∈ A, x * a ∈ B) (l : ℤ) :
    ∀ a ∈ A, (c.coaction O x).coeff l * a ∈ B := by
  intro a ha
  have e := hc.2.2.1 O hO a
  rw [← e]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Ideal.sum_mem _ fun m _ => ?_
  have h1 := hB _ (hx _ (hA a ha m)) (l + m)
  rw [map_mul, hc.2.2.2.1 O hO a m, AddMonoidAlgebra.coeff_mul_single_apply] at h1
  simpa using h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.exists_coeff_basicOpen (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hc : c.IsAdmissible) {O : W.affineOpens} (hO : O ∈ c.charts) (g : Γ(W, O.1)) {x : W}
    (hx : x ∈ W.basicOpen g) : ∃ l : ℤ, x ∈ W.basicOpen ((c.coaction O g).coeff l) := by
  by_contra hn
  simp only [not_exists] at hn
  rw [← hc.2.2.1 O hO g] at hx
  unfold Finsupp.sum at hx
  revert hx
  refine Finset.sum_induction _ (fun s => x ∉ W.basicOpen s) (fun a b ha hb h => ?_) ?_ (fun l _ => hn l)
  · exact (W.basicOpen_add_le a b h).elim ha hb
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.exists_pow_mul_mem_of_basicOpen_le [IsLocallyNoetherian W] (O : W.affineOpens) (f : Γ(W, O.1)) {A B : W.IdealSheafData}
    (hD : A.ideal (W.affineBasicOpen f) ≤ B.ideal (W.affineBasicOpen f)) :
    ∃ N : ℕ, ∀ a ∈ A.ideal O, f ^ N * a ∈ B.ideal O := by
  have hnoeth : IsNoetherianRing Γ(W, O.1) := IsLocallyNoetherian.component_noetherian O
  let F := W.presheaf.map (homOfLE (W.basicOpen_le f)).op
  let _ : Algebra Γ(W, O.1) Γ(W, W.basicOpen f) := F.hom.toAlgebra
  have hloc : IsLocalization.Away f Γ(W, W.basicOpen f) := O.2.isLocalization_of_eq_basicOpen _ _ rfl
  have hA := A.map_ideal_basicOpen O f
  have hB := B.map_ideal_basicOpen O f
  have hpow : ∀ k ∈ A.ideal O, ∃ n : ℕ, f ^ n * k ∈ B.ideal O := by
    intro k hk
    have h1 : algebraMap Γ(W, O.1) Γ(W, W.basicOpen f) k ∈
        (B.ideal O).map (algebraMap Γ(W, O.1) Γ(W, W.basicOpen f)) := by
      have : F.hom k ∈ A.ideal (W.affineBasicOpen f) := by
        rw [← hA]; exact Ideal.mem_map_of_mem _ hk
      have := hD this
      rw [← hB] at this
      exact this
    obtain ⟨m, ⟨n, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := Submonoid.powers f)
      (S := Γ(W, W.basicOpen f)) (I := B.ideal O) (x := k)).mp h1
    exact ⟨n, hm⟩
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (A.ideal O) : (A.ideal O).FG)
  choose! nf hnf using hpow
  refine ⟨S.sup nf, fun k hk => ?_⟩
  rw [← hS] at hk
  refine Submodule.span_induction (fun s hs => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun a x _ hx => ?_) hk
  · have hsA : s ∈ A.ideal O := by rw [← hS]; exact Submodule.subset_span hs
    have := Ideal.mul_mem_left _ (f ^ (S.sup nf - nf s)) (hnf s hsA)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hs)] at this
    exact this
  · simp
  · rw [mul_add]; exact Ideal.add_mem _ hx hy
  · rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.ideal_basicOpen_eq_of_mul_mem (O : W.affineOpens) (s : Γ(W, O.1)) {A B : W.IdealSheafData}
    (hs : ∀ a ∈ A.ideal O, s * a ∈ B.ideal O) (hBA : B.ideal O ≤ A.ideal O) :
    A.ideal (W.affineBasicOpen s) = B.ideal (W.affineBasicOpen s) := by
  rw [← A.map_ideal_basicOpen O s, ← B.map_ideal_basicOpen O s]
  refine le_antisymm ?_ (Ideal.map_mono hBA)
  refine Ideal.map_le_of_le_comap fun a ha => ?_
  let F := W.presheaf.map (homOfLE (W.basicOpen_le s)).op
  have hu : IsUnit (F.hom s) := RingedSpace.isUnit_res_basicOpen _ s
  obtain ⟨v, hv⟩ := hu
  have e : F.hom a = (↑v⁻¹ : Γ(W, W.basicOpen s)) * F.hom (s * a) := by
    rw [map_mul, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
  have key : F.hom a ∈ Ideal.map F.hom (B.ideal O) := by
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hs a ha))
  exact key

section
variable {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0) (ρ : W ⟶ Er.EE)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.appLE_map_global (Q : Er.EE.Opens) (O : W.Opens) (h : O ≤ ρ ⁻¹ᵁ Q) (x : Γ(Er.EE, ⊤)) :
    (ρ.appLE Q O h).hom (Er.EE.presheaf.map (homOfLE (le_top : Q ≤ ⊤)).op x) =
      W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ.appTop x) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.app_restrict_comm ρ le_top h le_top x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.global_section_mem_weight_zero (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hu : c.IsWeightedOver Er q ρ) (U0 : Y0.affineOpens) {O : W.affineOpens} (hO : O ∈ c.charts)
    (h : O.1 ≤ ρ ⁻¹ᵁ (q ⁻¹ᵁ U0.1)) :
    W.presheaf.map (homOfLE (le_top : O.1 ≤ ⊤)).op (ρ.appTop Er.boundaryFunction) ∈ c.weight O 0 := by
  obtain ⟨-, hT, hw⟩ := hu.2 U0 O hO h
  have := c.mul_mem_weight O (c.pow_mem_weight O hT Er.r0) hw
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow]
  convert this using 2
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_comap_truncationIdeal (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hu : c.IsWeightedOver Er q ρ) (N : ℕ) (U0 : Y0.affineOpens) (hQ : IsAffineOpen (q ⁻¹ᵁ U0.1))
    {O : W.affineOpens} (hO : O ∈ c.charts) (h : O.1 ≤ ρ ⁻¹ᵁ (q ⁻¹ᵁ U0.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O (((Er.paramPowIdeal N).comap ρ).ideal O) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine Er.EE W ρ (Er.paramPowIdeal N) ⟨q ⁻¹ᵁ U0.1, hQ⟩ O h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_span_singleton c O (m := 0) ?_
  rw [RingHom.comp_apply]
  refine (congrArg (· ∈ c.weight O 0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.appLE_map_global Er ρ (q ⁻¹ᵁ U0.1) O.1 h (Er.boundaryFunction ^ (N - 1)))).mpr ?_
  have := c.pow_mem_weight O (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.global_section_mem_weight_zero Er q ρ c hu U0 hO h) (N - 1)
  rw [mul_zero] at this
  simpa only [map_pow] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_comap_levelIdeal {E0 : Scheme.{u}} (q : Er.EE ⟶ E0) (I0 : E0.IdealSheafData) (hEr : Er.I = I0.comap q)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hu : c.IsWeightedOver Er q ρ) (N : ℕ) (U0 : E0.affineOpens) (hQ : IsAffineOpen (q ⁻¹ᵁ U0.1))
    {O : W.affineOpens} (hO : O ∈ c.charts) (h : O.1 ≤ ρ ⁻¹ᵁ (q ⁻¹ᵁ U0.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O (((Er.idealSupParamPow N).comap ρ).ideal O) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine Er.EE W ρ (Er.idealSupParamPow N) ⟨q ⁻¹ᵁ U0.1, hQ⟩ O h]
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O (Ideal.map (ρ.appLE (q ⁻¹ᵁ U0.1) O.1 h).hom
    (Er.I.ideal ⟨q ⁻¹ᵁ U0.1, hQ⟩ ⊔ (Er.paramPowIdeal N).ideal ⟨q ⁻¹ᵁ U0.1, hQ⟩))
  rw [Ideal.map_sup, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine Er.EE W ρ Er.I ⟨q ⁻¹ᵁ U0.1, hQ⟩ O h,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine Er.EE W ρ (Er.paramPowIdeal N) ⟨q ⁻¹ᵁ U0.1, hQ⟩ O h]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_sup c O ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_comap_truncationIdeal Er q ρ c hu N U0 hQ hO h)
  rw [hEr, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine E0 W (ρ ≫ q) I0 U0 O h]
  obtain ⟨hg0, -, -⟩ := hu.2 U0 O hO h
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_ideal_coeff_mem c O _ _ fun a _ => ?_
  have e : ((ρ ≫ q).appLE U0.1 O.1 h).hom a = W.presheaf.map (homOfLE h).op (ρ.app _ (q.app U0.1 a)) := by
    simp [Scheme.Hom.appLE]
  rw [e]; exact hg0 a

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_cover_stable {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionCoverStable.{u} p := by
  intro Tr κ E Er q t U hRH cW hcW hcWu x hx
  obtain ⟨-, -, hUp, -, -, -, hRun⟩ := hRH
  have hEr : Er.I = E.I.comap q := hUp.1.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hR, -⟩ := hRun
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : LocallyOfFiniteType (U.T1.level κ.L).2.str := (U.T1.level κ.L).2.crs.2.1
  have : IsLocallyNoetherian (U.T1.level κ.L).2.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (U.T1.level κ.L).2.str
  obtain ⟨W0, hxW0, hEq⟩ := (hR x).1 hx
  obtain ⟨O, hO, A0, hQ, hxO, hOle⟩ := hcWu.1 x
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter O.2 W0.2 x ⟨hxO, hxW0⟩
  set Aid := (Er.idealSupParamPow κ.N).comap U.firstTowerToBase
  set Bid := (Er.paramPowIdeal κ.N).comap U.firstTowerToBase
  have hDD : (U.T1.level κ.L).2.V.affineBasicOpen f = (U.T1.level κ.L).2.V.affineBasicOpen g := Subtype.ext hfg
  have hD : Aid.ideal ((U.T1.level κ.L).2.V.affineBasicOpen f) ≤ Bid.ideal ((U.T1.level κ.L).2.V.affineBasicOpen f) := by
    rw [hDD, ← Aid.map_ideal_basicOpen W0 g, ← Bid.map_ideal_basicOpen W0 g, hEq]
    exact le_rfl
  obtain ⟨N0, hN0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.exists_pow_mul_mem_of_basicOpen_le O f hD
  have hN : ∀ a ∈ Aid.ideal O, f ^ (N0 + 1) * a ∈ Bid.ideal O := fun a ha => by
    rw [pow_succ', mul_assoc]; exact Ideal.mul_mem_left _ _ (hN0 a ha)
  have hxN : x ∈ (U.T1.level κ.L).2.V.basicOpen (f ^ (N0 + 1)) := by
    rw [Scheme.basicOpen_pow _ _ (Nat.succ_pos _)]; exact hxf
  obtain ⟨l, hxl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.exists_coeff_basicOpen cW hcW hO _ hxN
  have hIN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_comap_levelIdeal Er U.firstTowerToBase q E.I hEr cW hcWu κ.N A0 hQ hO hOle
  have hTN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_comap_truncationIdeal Er q U.firstTowerToBase cW hcWu κ.N A0 hQ hO hOle
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.coeff_mul_mem_of_colon cW hcW hO hIN hTN _ hN l
  have hBA : Bid.ideal O ≤ Aid.ideal O :=
    (Scheme.IdealSheafData.comap_mono U.firstTowerToBase (le_sup_right : Er.paramPowIdeal κ.N ≤ Er.idealSupParamPow κ.N)) O
  have hst := hcW.2.2.2.2.2 O hO l _ (hcW.2.2.2.1 O hO (f ^ (N0 + 1)) l)
  refine ⟨_, hst, hxl, fun z hz => (hR z).2 ⟨_, hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.ideal_basicOpen_eq_of_mul_mem O _ hs hBA⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.HomogeneousIdealStability
