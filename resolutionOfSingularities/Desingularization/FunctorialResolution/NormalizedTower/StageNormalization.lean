import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.NormalityUnderSmoothMaps
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.NormalizedTower

open Ingredients

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

lemma stage_isProper (V : Desingularization.Functorial.Variety k) (i : ℕ) : IsProper ((R.T V).toBase i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.1

lemma stage_isReduced (V : Desingularization.Functorial.Variety k) (i : ℕ) : IsReduced ((R.T V).stage i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.2.1

lemma stage_locallyOfFiniteType (V : Desingularization.Functorial.Variety k) (i : ℕ) : LocallyOfFiniteType ((R.T V).toBase i ≫ V.structureMap) := by
  have := stage_isProper R V i
  have := V.locally_of_finite_type
  infer_instance

lemma stage_quasiCompact (V : Desingularization.Functorial.Variety k) (i : ℕ) : QuasiCompact ((R.T V).toBase i ≫ V.structureMap) := by
  have := stage_isProper R V i
  have := V.quasi_compact
  infer_instance

lemma stage_isLocallyNoetherian (V : Desingularization.Functorial.Variety k) (i : ℕ) : IsLocallyNoetherian ((R.T V).stage i) := by
  have := stage_locallyOfFiniteType R V i
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.T V).toBase i ≫ V.structureMap)

theorem isNormalization_pullback_of_smooth {X X' N : Scheme.{u}} {ν : N ⟶ X} (hν : IsNormalization ν) (g : X' ⟶ X) [Smooth g] :
    IsNormalization (pullback.snd ν g) := by
  obtain ⟨hfin, hnorm, U, hU, hiso, hpre⟩ := hν
  refine ⟨?_, isNormalScheme_of_smooth (pullback.fst ν g) hnorm, g ⁻¹ᵁ U, ?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback ν g) hfin
  · exact hU.preimage g.isOpenMap
  · have hB := isPullback_morphismRestrict ν U
    have hcond : (pullback.snd ν g ∣_ (g ⁻¹ᵁ U) ≫ g ∣_ U) ≫ U.ι =
        ((pullback.snd ν g ⁻¹ᵁ (g ⁻¹ᵁ U)).ι ≫ pullback.fst ν g) ≫ ν := by
      simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, pullback.condition]
    have big : IsPullback ((pullback.snd ν g ⁻¹ᵁ (g ⁻¹ᵁ U)).ι ≫ pullback.fst ν g)
        (pullback.snd ν g ∣_ (g ⁻¹ᵁ U)) ν ((g ⁻¹ᵁ U).ι ≫ g) :=
      (isPullback_morphismRestrict (pullback.snd ν g) (g ⁻¹ᵁ U)).flip.paste_horiz (IsPullback.of_hasPullback ν g)
    have big' : IsPullback (hB.lift _ _ hcond ≫ (ν ⁻¹ᵁ U).ι) (pullback.snd ν g ∣_ (g ⁻¹ᵁ U)) ν (g ∣_ U ≫ U.ι) := by
      rw [hB.lift_snd, morphismRestrict_ι]
      exact big
    have T := big'.of_right (hB.lift_fst _ _ hcond) hB.flip
    exact (MorphismProperty.isomorphisms Scheme).of_isPullback T hiso
  · have hd := hpre.preimage (pullback.fst ν g).isOpenMap
    convert hd using 1
    ext x
    change g.base ((pullback.snd ν g).base x) ∈ U ↔ ν.base ((pullback.fst ν g).base x) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]

variable [PerfectField k] (hNE : NormalizationExists.{u})

include hNE in
lemma exists_stage_normalization (V : Desingularization.Functorial.Variety k) (i : ℕ) : ∃ (N : Scheme.{u}) (ν : N ⟶ (R.T V).stage i), IsNormalization ν := by
  exact hNE k ((R.T V).stage i) ((R.T V).toBase i ≫ V.structureMap) (stage_isReduced R V i)
    (stage_locallyOfFiniteType R V i) (stage_quasiCompact R V i)

noncomputable def stageNormalization (V : Desingularization.Functorial.Variety k) (i : ℕ) : Scheme.{u} := Classical.choose (exists_stage_normalization R hNE V i)

noncomputable def stageNormalizationMap (V : Desingularization.Functorial.Variety k) (i : ℕ) : stageNormalization R hNE V i ⟶ (R.T V).stage i :=
  Classical.choose (Classical.choose_spec (exists_stage_normalization R hNE V i))

lemma isNormalization_stageNormalizationMap (V : Desingularization.Functorial.Variety k) (i : ℕ) : IsNormalization (stageNormalizationMap R hNE V i) := by
  exact Classical.choose_spec (Classical.choose_spec (exists_stage_normalization R hNE V i))

noncomputable def stageZeroIso (V : Desingularization.Functorial.Variety k) : (R.T V).stage 0 ≅ V.scheme := @asIso _ _ _ _ ((R.T V).toBase 0) (R.T V).isIso_toBase_zero

noncomputable def stageIdeal (V : Desingularization.Functorial.Variety k) (d : ℕ → ℕ) : ℕ → V.scheme.IdealSheafData
  | 0 => ⊤
  | 1 => ((R.T V).center 0).comap (stageZeroIso R V).inv
  | i + 2 => Composition.composedIdeal (stageNormalizationMap R hNE V (i + 1) ≫ (R.T V).toBase (i + 1)) (stageIdeal V d (i + 1))
      (((R.T V).center (i + 1)).comap (stageNormalizationMap R hNE V (i + 1))) (d (i + 1))

lemma stageIdeal_succ_succ (V : Desingularization.Functorial.Variety k) (d : ℕ → ℕ) (i : ℕ) :
    stageIdeal R hNE V d (i + 2) = Composition.composedIdeal (stageNormalizationMap R hNE V (i + 1) ≫ (R.T V).toBase (i + 1)) (stageIdeal R hNE V d (i + 1))
      (((R.T V).center (i + 1)).comap (stageNormalizationMap R hNE V (i + 1))) (d (i + 1)) := rfl

lemma stageIdeal_congr (V : Desingularization.Functorial.Variety k) {d d' : ℕ → ℕ} : ∀ i, (∀ m < i, d m = d' m) → stageIdeal R hNE V d i = stageIdeal R hNE V d' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h
    match i, ih, h with
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | i + 2, ih, h =>
      rw [stageIdeal_succ_succ, stageIdeal_succ_succ, ih (i + 1) (by omega) (fun m hm => h m (by omega)),
        h (i + 1) (by omega)]

theorem stageIdeal_comap_smooth (hNU : NormalizationUnique.{u}) {V Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y V) (d : ℕ → ℕ) :
    ∀ i, (stageIdeal R hNE V d i).comap b.f = stageIdeal R hNE Y d i := by
  haveI := b.smooth
  obtain ⟨g, hg⟩ := R.func V Y b
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => exact Scheme.IdealSheafData.comap_top _
    | 1, _ =>
      change (((R.T V).center 0).comap (stageZeroIso R V).inv).comap b.f = ((R.T Y).center 0).comap (stageZeroIso R Y).inv
      have e0 : b.f ≫ (stageZeroIso R V).inv = (stageZeroIso R Y).inv ≫ g 0 := by
        rw [Iso.comp_inv_eq, Category.assoc]
        change b.f = (stageZeroIso R Y).inv ≫ g 0 ≫ (R.T V).toBase 0
        rw [(hg 0).1.w]
        change b.f = (stageZeroIso R Y).inv ≫ (stageZeroIso R Y).hom ≫ b.f
        rw [Iso.inv_hom_id_assoc]
      rw [← Scheme.IdealSheafData.comap_comp, e0, Scheme.IdealSheafData.comap_comp, ← (hg 0).2.2.2]
    | i + 2, ih =>
      have hgi := hg (i + 1)
      haveI hsm : Smooth (g (i + 1)) := MorphismProperty.of_isPullback (P := @Smooth) hgi.1.flip b.smooth
      haveI := stage_isLocallyNoetherian R Y (i + 1)
      haveI := stage_isReduced R Y (i + 1)
      have hNV := isNormalization_stageNormalizationMap R hNE V (i + 1)
      have hNY := isNormalization_stageNormalizationMap R hNE Y (i + 1)
      have hPN := isNormalization_pullback_of_smooth hNV (g (i + 1))
      obtain ⟨e, he⟩ := hNU _ _ _ _ _ hPN hNY
      haveI := hNV.1
      haveI := stage_isProper R V (i + 1)
      have hsq := (IsPullback.of_hasPullback (stageNormalizationMap R hNE V (i + 1)) (g (i + 1))).paste_vert hgi.1
      rw [stageIdeal_succ_succ, stageIdeal_succ_succ]
      change (Scheme.IdealSheafData.map _ _).comap b.f = Scheme.IdealSheafData.map _ _
      rw [map_comap_of_flat hsq, ← map_comap_of_iso e, reassoc_of% he]
      congr 1
      rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
        Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, reassoc_of% he, he,
        ← ih (i + 1) (by omega), ← Scheme.IdealSheafData.comap_comp, hgi.2.2.2, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition_assoc, hgi.1.w, pullback.condition]
      simp only [Category.assoc]

end Desingularization.FunctorialResolution.NormalizedTower
