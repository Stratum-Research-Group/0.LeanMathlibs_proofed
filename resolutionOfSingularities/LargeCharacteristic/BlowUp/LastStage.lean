import LargeCharacteristic.StatementPrincipalisation
import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.BlowUp.Existence
import LargeCharacteristic.BlowUp.StageCharts
import LargeCharacteristic.BlowUp.ChartTransfer
import LargeCharacteristic.BlowUp.StagePower

universe u

open CategoryTheory AlgebraicGeometry Topology

namespace LargeCharacteristic.BlowUp

private theorem lastStage_stalk_regular_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (y : U) : IsRegularLocalRing (X.presheaf.stalk (y : X)) ↔
      IsRegularLocalRing (Localization.AtPrime (hU.primeIdealOf y).asIdeal) := by
  let := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  let e := IsLocalization.algEquiv (hU.primeIdealOf y).asIdeal.primeCompl
    (X.presheaf.stalk (y : X)) (Localization.AtPrime (hU.primeIdealOf y).asIdeal)
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e.toRingEquiv,
    fun h => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv⟩

private theorem lastStage_mem_basicOpen_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (y : U) (s : Γ(X, U)) : (y : X) ∈ X.basicOpen s ↔ s ∉ (hU.primeIdealOf y).asIdeal := by
  let := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  rw [Scheme.mem_basicOpen X s y y.2]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ (hU.primeIdealOf y).asIdeal s

private theorem lastStage_mem_support_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (y : (U : X.Opens)) :
    (y : X) ∈ I.support ↔ I.ideal U ≤ (U.2.primeIdealOf y).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem y.2, Scheme.mem_zeroLocus_iff]
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · by_contra hn
    exact h s hs ((lastStage_mem_basicOpen_iff U.2 y s).mpr hn)
  · rw [lastStage_mem_basicOpen_iff U.2 y s, not_not]
    exact h hs

private theorem lastStage_exists_point {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (x : Ideal Γ(X, V)) [hx : x.IsPrime] : ∃ y : V, (hV.primeIdealOf y).asIdeal = x := by
  let P : Spec Γ(X, V) := (⟨x, hx⟩ : PrimeSpectrum Γ(X, V))
  have hmem : hV.fromSpec P ∈ (V : Set X) := by
    have h : hV.fromSpec P ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h1 := hV.fromSpec_primeIdealOf ⟨_, hmem⟩
  have h2 : hV.primeIdealOf ⟨_, hmem⟩ = P :=
    hV.fromSpec.isOpenEmbedding.injective h1
  rw [h2]

theorem isNoetherianRing_of_resolutionHypotheses {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (U : X.affineOpens) :
    IsNoetherianRing Γ(X, U) := by
  have : LocallyOfFiniteType f := hX.2.2.1
  let φ : k →+* Γ(X, U) :=
    (f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let : Algebra k Γ(X, U) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := by
    have h1 := f.finiteType_appLE (U := ⊤) (isAffineOpen_top _) U.2 (by simp)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
    exact RingHom.FiniteType.comp h1 h2
  exact Algebra.FiniteType.isNoetherianRing k _

theorem Stage.exists_pow_eq {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (st : Stage X)
    (hS1 : ∀ U, (st.affine U).S1) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n := by
  classical
  have : QuasiCompact f := hX.2.2.2.1
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).isOpen)
    (fun x _ => by
      have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  have hU : ∀ U : X.affineOpens, ∃ c, 1 ≤ c ∧ ∀ k, 1 ≤ k → ∀ n, 1 ≤ n →
      (st.J ((n * (k * c)) • st.lam)).ideal U = ((st.J ((k * c) • st.lam)).ideal U) ^ n :=
    fun U => filtrationRees_exists_pow_eq _ _ _ (stagePower_fg (st.affine U) (hS1 U))
  choose c hc1 hc using hU
  refine ⟨∏ U ∈ t, c U, Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun U _ => Nat.one_le_iff_ne_zero.mp (hc1 U)), fun n hn => ?_⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : t => U.1) ?_ fun U => ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hUt⟩, hxU⟩
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c U.2
    have hk1 : 1 ≤ k := by
      refine Nat.one_le_iff_ne_zero.mpr fun hk0 => ?_
      rw [hk0, mul_zero] at hk
      exact (Finset.prod_ne_zero_iff.mpr fun U _ => Nat.one_le_iff_ne_zero.mp (hc1 U)) hk
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hk, mul_comm (c U.1) k]
    exact hc U.1 k hk1 n hn

theorem Stage.not_mem_support_of_S4 {X : Scheme.{u}} (st : Stage X) (U₀ : Set X)
    (hS4 : ∀ U, (st.affine U).S4 (primesIn U₀ U)) (l : Fin st.r → ℤ) :
    ∀ x ∈ U₀, x ∉ (st.J l).support := by
  intro x hx hsupp
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : X.Opens)) trivial
  let U : X.affineOpens := ⟨V, hV⟩
  have hP : (U.2.primeIdealOf ⟨x, hxV⟩).asIdeal ∈ primesIn U₀ U := ⟨⟨x, hxV⟩, hx, rfl⟩
  exact hS4 U _ hP l ((lastStage_mem_support_iff (st.J l) U ⟨x, hxV⟩).mp hsupp)

theorem mem_primesIn_iff {X : Scheme.{u}} (I : X.IdealSheafData) (U₀ : Set X)
    (hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    (U : X.affineOpens) (x : Ideal Γ(X, U)) [x.IsPrime] :
    x ∈ primesIn U₀ U ↔ IsRegularLocalRing (Localization.AtPrime x) ∧ ¬ I.ideal U ≤ x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := (hU₀ _).mp hy
    exact ⟨(lastStage_stalk_regular_iff U.2 y).mp h1,
      fun h => h2 ((lastStage_mem_support_iff I U y).mpr h)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy⟩ := lastStage_exists_point U.2 x
    subst hy
    exact ⟨y, (hU₀ _).mpr ⟨(lastStage_stalk_regular_iff U.2 y).mpr h1,
      fun h => h2 ((lastStage_mem_support_iff I U y).mp h)⟩, rfl⟩

theorem not_mem_support_of_isNonzeroAtGenericPoints {k : Type u} [Field k] {d : ℕ}
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f)
    (I : X.IdealSheafData) (hI : IsNonzeroAtGenericPoints I) :
    ∀ x : X, (∀ y : X, y ⤳ x → y = x) → x ∉ I.support := by
  intro x hx hsupp
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hZc : IsClosed (irreducibleComponent x) := isClosed_of_mem_irreducibleComponents _ hZ
  have hg := hZ.1.isGenericPoint_genericPoint_closure
  rw [hZc.closure_eq] at hg
  have hηx : hZ.1.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hg.def]
    exact mem_irreducibleComponent
  have heq := hx _ hηx
  have hcl : closure {x} ∈ irreducibleComponents X := by
    rw [← heq, hg.def]
    exact hZ
  obtain ⟨V, hxV, hne⟩ := hI x hcl
  have : IsReduced X := hX.1
  have hF := isField_stalk_of_closure_mem_irreducibleComponents (X := X) x hcl
  let := hF.toField
  have htop : Ideal.map (X.presheaf.germ V x hxV).hom (I.ideal V) = ⊤ :=
    (Ideal.eq_bot_or_top _).resolve_left hne
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxV, Scheme.mem_zeroLocus_iff] at hsupp
  have hle : Ideal.map (X.presheaf.germ V x hxV).hom (I.ideal V) ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hsupp s hs ((Scheme.mem_basicOpen X s x hxV).mpr hu)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))

theorem exists_blowUp_of_isLast {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (I : X.IdealSheafData)
    (U₀ : X.Opens)
    (hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    (st : Stage X) (hst : st.IsLast (U₀ : Set X) I) :
    ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      IsBlowUp J π ∧ (∀ x ∈ U₀, x ∉ J.support) ∧ IsRegularScheme W ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
        ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
          Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
          ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
          ∀ (w' : W) (h : w' ⤳ w),
            (w' ∈ π ⁻¹ᵁ U₀ ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))) ∧
      IsEffectiveCartier (inverseImageIdeal I π) := by
  obtain ⟨c, hc1, hc⟩ := Stage.exists_pow_eq f hX st fun U => (hst.1 U).1
  obtain ⟨W, π, hπ⟩ := exists_isBlowUp (st.J (c • st.lam))
  have hc' : ∀ U : X.affineOpens, ∀ n : ℕ, 1 ≤ n →
      (st.affine U).J ((n * c) • (st.affine U).lam) =
        (st.affine U).J (c • (st.affine U).lam) ^ n := fun U n hn => by
    change (st.J ((n * c) • st.lam)).ideal U = (st.J (c • st.lam)).ideal U ^ n
    rw [hc n hn, Scheme.IdealSheafData.ideal_pow]
    rfl
  obtain ⟨hreg, hsnc⟩ := regular_snc_of_charts hπ U₀ fun U g P hP => by
    have := isNoetherianRing_of_resolutionHypotheses f hX U
    obtain ⟨h1, h2, h3, h4, h6, h7, -⟩ := hst.1 U
    exact AffineStage.chart_regular_snc (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 (hst.2 U)
      (fun x _ => mem_primesIn_iff I U₀ hU₀ U x) c hc1 (hc' U) g.2 P (hP := hP)
  refine ⟨st.J (c • st.lam), W, π, hπ,
    Stage.not_mem_support_of_S4 st U₀ (fun U => (hst.1 U).2.2.2.1) _, hreg, hsnc,
    isEffectiveCartier_of_charts hπ I fun U g P hP => ?_⟩
  have := isNoetherianRing_of_resolutionHypotheses f hX U
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst.1 U
  exact AffineStage.chart_principal (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 h8 (hst.2 U)
    c hc1 (hc' U) g.2 P (hP := hP)

end LargeCharacteristic.BlowUp
