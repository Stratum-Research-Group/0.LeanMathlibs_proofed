import Foliation.AllRanks.Global.Stages.NodeTransformOnClass
import Foliation.AllRanks.Global.Stages.ReesAlgebraNearPrime

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

theorem invariantLexLt_append_left (l : List ℚ) {a b : List ℚ} (h : InvariantLexLt a b) : InvariantLexLt (l ++ a) (l ++ b) := by
  unfold InvariantLexLt at *
  simp only [List.map_append, List.append_assoc]
  exact List.append_left_lt h

theorem invariantLexLe_append_left (l : List ℚ) {a b : List ℚ} (h : InvariantLexLe a b) : InvariantLexLe (l ++ a) (l ++ b) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (invariantLexLt_append_left l h)

theorem invariantLexLt_irrefl' (a : List ℚ) : ¬ InvariantLexLt a a := by
  intro h
  rw [invariantLexLt_iff_invToLex_lt] at h
  exact lt_irrefl _ h

theorem belowClass_of_invariantLexLe_of_lt {n n0 : ℕ} {a b u0 v : List ℚ} (hle : InvariantLexLe a b) (he : EquivInvariantPair (n, b) (n0, u0))
    (hlt : InvariantLexLt u0 v) : BelowClass (n, a) (n0, v) := by
  obtain ⟨k, k', hn, hl⟩ := he
  refine ⟨k, k', hn, ?_⟩
  have h1 := invariantLexLe_append_left (List.replicate k (1 : ℚ)) hle
  have h2 := invariantLexLt_append_left (List.replicate k' (1 : ℚ)) hlt
  have hl' : List.replicate k (1 : ℚ) ++ b = List.replicate k' (1 : ℚ) ++ u0 := hl
  rw [hl'] at h1
  exact invariantLexLt_of_invariantLexLe_of_invariantLexLt h1 h2

section Node

variable {T : Type u} [CommRing T] [IsLocalRing T]

theorem pointIdeal_isPrime (D : PointedDatum.{u, u} T) : D.pointIdeal.IsPrime := by
  unfold PointedDatum.pointIdeal
  infer_instance

theorem relIdeal_le_pointIdeal (D : PointedDatum.{u, u} T) (hD : D.IsDatumWithIdealInKer) : D.Δ.ideal ≤ D.pointIdeal := fun r hr => by
  show D.π r ∈ IsLocalRing.maximalIdeal T
  rw [RingHom.mem_ker.mp (hD.2 hr)]
  exact Ideal.zero_mem _

theorem isUnit_of_notMem_pointIdeal (D : PointedDatum.{u, u} T) {a : D.M} (ha : a ∉ D.pointIdeal) : IsUnit (D.π a) := by
  by_contra h
  exact ha ((IsLocalRing.mem_maximalIdeal _).mpr h)

theorem notMem_pointIdeal_of_isUnit (D : PointedDatum.{u, u} T) {a : D.M} (ha : IsUnit (D.π a)) : a ∉ D.pointIdeal := by
  intro hm
  exact (IsLocalRing.mem_maximalIdeal _).mp hm ha

end Node

section Loc

variable {M L : Type u} [CommRing M] [CommRing L]

theorem localizationAway_lift_algebraMap (h : M) {g : M →+* L} (hg : IsUnit (g h)) (f : M) :
    IsLocalization.Away.lift (S := Localization.Away h) h hg (algebraMap M _ f) = g f :=
  IsLocalization.lift_eq _ _

theorem isUnit_algebraMap_away_mul_left (h a : M) : IsUnit (algebraMap M (Localization.Away (h * a)) h) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (h * a)) (h * a)
  rw [_root_.map_mul] at this
  exact isUnit_of_mul_isUnit_left this

theorem isUnit_algebraMap_away_mul_right (h a : M) : IsUnit (algebraMap M (Localization.Away (h * a)) a) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (h * a)) (h * a)
  rw [_root_.map_mul] at this
  exact isUnit_of_mul_isUnit_right this

end Loc

section K2

variable {T L : Type u} [CommRing T] [IsLocalRing T] [CommRing L]

theorem exists_isRootAdjoinTransform_of_isUnit (ι : T →+* L) (hι : IsLocalHom ι) (n0 : ℕ) (v : List ℚ) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (D : PointedDatum.{u, u} T) (hD : D.IsDatumWithIdealInKer) (u0 : List ℚ) (hu0 : InvariantLexLt u0 v)
    (he : EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, u0)) (F : D.M) (hF : IsUnit (ι (D.π F)))
    (y : L) (hy : y ^ (w * N) = ι (D.π F)) :
    ∃ D1 : PointedDatum.{u, u} L, D1.IsDatumWithIdealInKer ∧ IsRootAdjoinTransform ι n0 v w N D y D1 := by
  classical
  have hq : D.pointIdeal.IsPrime := pointIdeal_isPrime D
  have hR := relIdeal_le_pointIdeal D hD
  obtain ⟨xs, hrun, -⟩ := (AnyUniverse.contactsLeRankAndRunExists D.Δ D.pointIdeal hD.1 hq hR).2
  obtain ⟨h0, hh0, hnear⟩ := (AnyUniverse.invariantUpperSemicontinuous D.Δ hD.1).2.2 D.pointIdeal hq hR xs hrun
  have hπF : IsUnit (D.π F) := isUnit_of_map_unit ι _ hF
  have hFq : F ∉ D.pointIdeal := notMem_pointIdeal_of_isUnit D hπF
  have hhq : h0 * F ∉ D.pointIdeal := fun hm => (hq.mem_or_mem hm).elim hh0 hFq
  obtain ⟨Dh, hc, hdat⟩ := exists_datum_localization D.Δ hD.1 (h0 * F)
  have hπh : IsUnit ((ι.comp D.π) (h0 * F)) := (isUnit_of_notMem_pointIdeal D hhq).map ι
  have hFu : IsUnit (algebraMap D.M (Localization.Away (h0 * F)) F) := isUnit_algebraMap_away_mul_right h0 F
  have hwN : 1 ≤ w * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨D1o, hD1c, -, hD1dat⟩ := AnyUniverse.adjoinUnitRootIsDatum
    (D.Δ.baseChange (algebraMap D.M (Localization.Away (h0 * F))) Dh) (w * N) hdat hwN _ hFu
  let φh : Localization.Away (h0 * F) →+* L := IsLocalization.Away.lift (h0 * F) hπh
  have hφh : ∀ f, φh (algebraMap D.M _ f) = ι (D.π f) := fun f => localizationAway_lift_algebraMap (h0 * F) hπh f
  have hev : (X ^ (w * N) - Polynomial.C (algebraMap D.M (Localization.Away (h0 * F)) F)).eval₂ φh y = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hφh, hy, sub_self]
  let φ1 : RootAdjoinedRing (w * N) (algebraMap D.M (Localization.Away (h0 * F)) F) →+* L := AdjoinRoot.lift φh y hev
  have hφ1 : ∀ f, φ1 (algebraMap (Localization.Away (h0 * F)) _ f) = φh f := fun f => by
    rw [AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.lift_of hev
  let D1 : PointedDatum.{u, u} L := ⟨RootAdjoinedRing (w * N) (algebraMap D.M (Localization.Away (h0 * F)) F),
    (D.Δ.baseChange (algebraMap D.M (Localization.Away (h0 * F))) Dh).baseChange
      (algebraMap (Localization.Away (h0 * F)) _) D1o, D.n, φ1⟩
  have hok : D1.IsDatumWithIdealInKer := by
    refine ⟨hD1dat, ?_⟩
    show Ideal.map _ (Ideal.map _ D.Δ.ideal) ≤ RingHom.ker φ1
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hφ1, hφh, RingHom.mem_ker.mp (hD.2 hr), _root_.map_zero]
  refine ⟨D1, hok, rfl, h0 * F, Dh, hπh, hc, ?_, algebraMap D.M _ F, hFu, D1o, RingEquiv.refl _, rfl, hD1c,
    fun i f => rfl, ?_, ?_, ?_⟩
  · intro P hP hRP
    have hRc : D.Δ.ideal ≤ P.comap (algebraMap D.M (Localization.Away (h0 * F))) :=
      Ideal.map_le_iff_le_comap.mp hRP
    have hcP : (P.comap (algebraMap D.M (Localization.Away (h0 * F)))).IsPrime := Ideal.IsPrime.comap _
    have hhP : h0 ∉ P.comap (algebraMap D.M (Localization.Away (h0 * F))) := by
      intro hm
      have hm' : algebraMap D.M (Localization.Away (h0 * F)) (h0 * F) ∈ P := by
        rw [_root_.map_mul]; exact P.mul_mem_right _ hm
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hm' (IsLocalization.Away.algebraMap_isUnit _))
    have hinv := (AnyUniverse.invariantBaseChange D.Δ (algebraMap D.M (Localization.Away (h0 * F))) Dh _ P hD.1 hdat hc
      hcP hRc hP rfl).2.1
    rw [hinv]
    exact belowClass_of_invariantLexLe_of_lt (hnear _ hcP hRc hhP).1 he hu0
  · show Ideal.map _ (Ideal.map _ D.Δ.ideal) = Ideal.map (RingHom.id _) (Ideal.map _ (Ideal.map _ D.Δ.ideal))
    rw [Ideal.map_id]
  · intro f
    show φ1 (algebraMap (Localization.Away (h0 * F)) _ (algebraMap D.M (Localization.Away (h0 * F)) f)) = _
    rw [hφ1, hφh]
  · show φ1 (AdjoinRoot.root _) = y
    exact AdjoinRoot.lift_root hev

end K2

end Foliation.AllRanks.Global.Stages

end
