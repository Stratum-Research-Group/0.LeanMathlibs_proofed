import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ExtendToMaximalIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

section

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : E.EE.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.T'})

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : E.EE.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.T' ^ E.r0 * E.w})

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.stalk_isDomain (x : E.EE) : IsDomain (E.EE.presheaf.stalk x) := by
  have := E.reg x
  exact _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.zeroLocus_rootedElement_eq : E.EE.zeroLocus (U := ⊤) {E.T' ^ E.r0 * E.w} = E.EE.zeroLocus (U := ⊤) {E.T'} := by
  rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton, Scheme.basicOpen_mul,
    Scheme.basicOpen_pow _ _ (by have := E.r0_pos; omega), Scheme.basicOpen_of_isUnit _ E.w_unit, inf_top_eq]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE) = E.EE.zeroLocus (U := ⊤) {E.T'} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.zeroLocus_rootedElement_eq]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.germ_root_ne_zero (x : E.EE) : E.EE.presheaf.germ ⊤ x trivial E.T' ≠ 0 := by
  intro h
  have hx : x ∈ E.EE.zeroLocus (U := ⊤) {E.T'} := by
    rw [Scheme.mem_zeroLocus_iff]
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [Scheme.mem_basicOpen E.EE E.T' x trivial, h]
    exact not_isUnit_zero
  exact E.T'_param x hx (h ▸ Submodule.zero_mem _)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isReduced : IsReduced E.EE := by
  have : ∀ x : E.EE, _root_.IsReduced (E.EE.presheaf.stalk x) := fun x => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.stalk_isDomain E x
    infer_instance
  exact isReduced_of_isReduced_stalk E.EE

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isNowhereDense_support_rootedIdeal : IsNowhereDense ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq, (Scheme.zeroLocus_isClosed _ _).isNowhereDense_iff]
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isReduced E
  let W : E.EE.Opens := ⟨interior (E.EE.zeroLocus (U := ⊤) {E.T'}), isOpen_interior⟩
  have hW : E.EE.basicOpen (E.EE.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op E.T') = ⊥ := by
    rw [Scheme.basicOpen_res]
    ext y
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy
    have := interior_subset hy
    rw [Scheme.mem_zeroLocus_iff] at this
    exact this E.T' rfl
  rw [AlgebraicGeometry.basicOpen_eq_bot_iff] at hW
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.germ_root_ne_zero E x
  have := congrArg (E.EE.presheaf.germ W x hx) hW
  rw [TopCat.Presheaf.germ_res_apply, map_zero] at this
  exact this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_ideal_eq (U : E.EE.affineOpens) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E).ideal U = Ideal.span {E.EE.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op E.T'} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal_ideal_eq (U : E.EE.affineOpens) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).ideal U = Ideal.span {E.EE.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (E.T' ^ E.r0 * E.w)} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.restrict_root_mem_nonZeroDivisors (U : E.EE.Opens) :
    E.EE.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op E.T' ∈ nonZeroDivisors Γ(E.EE, U) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro g hg
  apply TopCat.Presheaf.section_ext E.EE.sheaf U g 0
  intro y hy
  have h1 := congrArg (E.EE.presheaf.germ U y hy) hg
  rw [map_mul, TopCat.Presheaf.germ_res_apply, map_zero] at h1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.stalk_isDomain E y
  change E.EE.presheaf.germ U y hy g = E.EE.presheaf.germ U y hy 0
  rw [map_zero]
  rcases mul_eq_zero.mp h1 with h | h
  · first | exact absurd h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.germ_root_ne_zero E y) | exact h
  · exact absurd h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.germ_root_ne_zero E y)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.restrict_rootedElement_mem_nonZeroDivisors (U : E.EE.Opens) :
    E.EE.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (E.T' ^ E.r0 * E.w) ∈ nonZeroDivisors Γ(E.EE, U) := by
  rw [map_mul, map_pow]
  exact Submonoid.mul_mem _ (Submonoid.pow_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.restrict_root_mem_nonZeroDivisors E U) _)
    ((E.w_unit.map (E.EE.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom).mem_nonZeroDivisors)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isNormalCrossingsAt_rootedIdeal (x : E.EE) (hx : x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt E.EE (fun _ : Fin 1 => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E) x := by
  have hreg := E.reg x
  have hxZ : x ∈ E.EE.zeroLocus (U := ⊤) {E.T'} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq E ▸ hx
  have htm : E.EE.presheaf.germ ⊤ x trivial E.T' ∈ maximalIdeal (E.EE.presheaf.stalk x) := by
    rw [Scheme.mem_zeroLocus_iff] at hxZ
    have := hxZ E.T' rfl
    rw [Scheme.mem_basicOpen E.EE E.T' x trivial] at this
    exact (mem_maximalIdeal _).mpr this
  have hpart : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (![E.EE.presheaf.germ ⊤ x trivial E.T'] : Fin 1 → _) := by
    refine ⟨fun l => by fin_cases l; exact htm, ?_⟩
    rw [linearIndependent_unique_iff]
    rw [Ne, Ideal.toCotangent_eq_zero]
    exact E.T'_param x hxZ
  obtain ⟨c, y, -, hspan, hdim⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity.exists_append_span_eq_maximalIdeal
    (![E.EE.presheaf.germ ⊤ x trivial E.T']) hpart _ subset_rfl (Ideal.span_eq (maximalIdeal _))
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : E.EE.Opens) from trivial)
  refine ⟨hreg, 1 + c, Fin.append ![E.EE.presheaf.germ ⊤ x trivial E.T'] y, hspan, hdim,
    ⟨fun _ => Fin.castAdd c 0, fun a b _ => Subsingleton.elim a b, ?_⟩,
    ⟨⟨U, hU⟩, E.EE.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (E.T' ^ E.r0 * E.w), hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.restrict_rootedElement_mem_nonZeroDivisors E U,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal_ideal_eq E ⟨U, hU⟩⟩,
    fun x' _ hx' => ⟨0, hx'⟩⟩
  intro n x' h
  have key : E.EE.presheaf.stalkSpecializes h (E.EE.presheaf.germ ⊤ x trivial E.T') =
      E.EE.presheaf.germ ⊤ x' trivial E.T' := TopCat.Presheaf.germ_stalkSpecializes_apply _ _ h E.T'
  rw [Fin.append_left, Matrix.cons_val_zero, key]
  show x' ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE) ↔ _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [Scheme.mem_basicOpen E.EE E.T' x' trivial]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isColoredSncScheme_rootedIdeal : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p E.s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E) (fun _ : Fin 1 => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE)) := by
  refine ⟨E.sep, E.lft, E.qc, E.flat, E.reg, fun U => ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isNowhereDense_support_rootedIdeal E, Set.toFinite _,
    fun _ => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq E ▸ Scheme.zeroLocus_isClosed _ _), Set.iUnion_const _, fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isNormalCrossingsAt_rootedIdeal E x hx⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal_ideal_eq E U]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp E.p_mem
  exact Ideal.mem_span_singleton'.mpr ⟨E.EE.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op a,
    by rw [← map_mul, ha, map_natCast]⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_isLocallyPrincipalNonZeroDivisor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : E.EE.Opens) from trivial)
  exact ⟨⟨U, hU⟩, E.EE.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op E.T', hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.restrict_root_mem_nonZeroDivisors E U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_ideal_eq E ⟨U, hU⟩⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_pow_eq_rootedIdeal (U : E.EE.affineOpens) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E).ideal U ^ E.r0 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).ideal U := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_ideal_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal_ideal_eq, Ideal.span_singleton_pow, map_mul, map_pow,
    Ideal.span_singleton_mul_right_unit (E.w_unit.map (E.EE.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.windowData (n : ℕ) (hdim : ∀ x : E.EE, ringKrullDim (E.EE.presheaf.stalk x) ≤ n)
    (hr : 2 * n + 1 ≤ E.r0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p 1 where
  V := E.EE
  str := E.s
  π := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E
  B _ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E).support : Set E.EE)
  crs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isColoredSncScheme_rootedIdeal E
  Tm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E
  Tm_inv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_isLocallyPrincipalNonZeroDivisor E
  r0 := E.r0
  Tm_pow := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_pow_eq_rootedIdeal E
  n := n
  dim_le := hdim
  r0_ge := hr

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_window_data_of_rooted_setup (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsWindowDataOfRootedSetup.{u} p := by
  intro E n hdim hr
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.windowData E n hdim hr, Iso.refl _, Category.id_comp _, ?_, ?_, rfl, rfl⟩
  · exact (Scheme.IdealSheafData.comap_id (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E)).symm
  · exact (Scheme.IdealSheafData.comap_id (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E)).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
