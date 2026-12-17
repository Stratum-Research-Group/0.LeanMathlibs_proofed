import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.InvariantCoordinate
import Desingularization.SemistableReduction.InitialFrames.ArtinSchreierFiberCount
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.DeckPoints

theorem pointsDifferByDeck_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : UniversalPolydiscs.TowerProperties.{u} p) : PointsDifferByDeck k p := by
  classical
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' a a' ha ha' heq
  subst hκ
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have : IsAlgClosed P := hP.ac
  have hroot : ∀ x : P, ∃ y, y ^ p = x :=
    fun x => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  obtain ⟨r, hr⟩ := hst.tow
  have hPM : UniversalPolydiscs.IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hEM : UniversalPolydiscs.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hwb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w i) := fun i => (hst.quot.1 i).1.hasBoundedCoeffs
  have hYr : UniversalPolydiscs.IsArtinSchreierTower p r Y.w := Y.tow r hr
  have hYq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p Y.w := (hTL j E.Q hEM r Y.w hYr).1
  have hYb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i) := fun i => (hYq.1 i).1.hasBoundedCoeffs
  obtain ⟨hfibY, hDY⟩ := Desingularization.SemistableReduction.AffinoidFrames.FiberNorms.encard_fiber_eq_pow_and_mapsTo_of_isArtinSchreierTower hTL hEM E'.big.ac (E'.i : E.Q →+* E'.Q)
    (fun x => E'.iso x) hYr
  set F := {b | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w m)) =
    (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m))) m} with hFdef
  have hFc : F.encard = ((p ^ r : ℕ) : ℕ∞) := hfibY _ (hDY a ha)
  set D := {δ | IsDeckTransformation S hj δ} with hDdef
  obtain ⟨hfibP, -⟩ := Desingularization.SemistableReduction.AffinoidFrames.FiberNorms.encard_fiber_eq_pow_and_mapsTo_of_isArtinSchreierTower hTL hPM hP.ac (RingHom.id P) (fun x => rfl) hr
  simp only [map_id, RingHom.id_apply] at hfibP
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hcls : {a' : Fin j → P | HasSameFiberSupNorms S hj 0 a'} =
      {b | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (w m) = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (w m)) m} := by
    ext b
    constructor
    · intro h; exact ⟨h.1.2.1, fun m => ((hst.sep 0 b h0D h.1.2.1).2 h m).symm⟩
    · rintro ⟨hb, h⟩; exact (hst.sep 0 b h0D hb).1 fun m => (h m).symm
  have hclsc : {a' : Fin j → P | HasSameFiberSupNorms S hj 0 a'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    rw [hcls]
    exact hfibP _ fun m => Desingularization.SemistableReduction.AffinoidFrames.FiberNorms.norm_evalAt_lt_one_of_mem_openDisc (hst.quot.1 m).1 (hst.quot.1 m).2 h0D
  have hDimg : (fun δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ m)) '' D =
      {a' | HasSameFiberSupNorms S hj 0 a'} := by
    ext b; constructor
    · rintro ⟨δ, hδ, rfl⟩; exact hdeck.same δ hδ 0 h0D
    · intro hb
      obtain ⟨δ, ⟨hδ, hbδ⟩, -⟩ := hdeck.ex 0 b hb
      exact ⟨δ, hδ, hbδ.symm⟩
  have hDinj : Set.InjOn (fun δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P => fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ m)) D := by
    intro δ hδ δ' hδ' h
    have hs := hdeck.same δ hδ 0 h0D
    obtain ⟨δ0, -, huniq⟩ := hdeck.ex 0 _ hs
    rw [huniq δ ⟨hδ, rfl⟩, huniq δ' ⟨hδ', h⟩]
  have hDc : D.encard = ((p ^ r : ℕ) : ℕ∞) := by rw [← hDinj.encard_image, hDimg, hclsc]
  have hδb : ∀ δ, IsDeckTransformation S hj δ → ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := fun δ hδ m => (hδ.1.1 m).1.hasBoundedCoeffs
  let Θ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Fin j → E'.Q := fun δ =>
    if h : IsDeckTransformation S hj δ then deformedPoint Y E' a δ (hδb δ h) else 0
  have hΘ : ∀ δ (hδ : IsDeckTransformation S hj δ), Θ δ = deformedPoint Y E' a δ (hδb δ hδ) := fun δ hδ => dif_pos hδ
  obtain ⟨ρa, ha0, ha1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hkey : ∀ δ (hδ : IsDeckTransformation S hj δ), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (deformedPoint Y E' a δ (hδb δ hδ)) ∧
      ∀ g (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g), ∃ hcg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g),
        Y.taylorPoint E' a (extendVarsBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg) = Y.taylorPoint E' (deformedPoint Y E' a δ (hδb δ hδ)) (extendVarsBounded L g hg) := by
    intro δ hδ
    obtain ⟨ρ, hρ0, hρ1, hAdm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
    have hd1 := hdeck.disp δ hδ
    have hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ displacementNorm δ := fun m =>
      le_ciSup (Set.finite_range fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)).bddAbove m
    have hd0 : 0 ≤ displacementNorm δ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
    have hIn : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (deformedPoint Y E' a δ (hδb δ hδ)) := fun m =>
      (norm_deformedPoint_le Y E' ha0 ha1 hra (fun m => (hAdm m).1) hd m).trans_lt (max_lt ha1 hd1)
    exact ⟨hIn, fun g hg => ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg,
      taylorPoint_extendVarsBounded_subst hroot Y E' ha hAdm hρ0 hρ1 hd0 hd1 hd (hδb δ hδ) hIn g hg⟩⟩
  have hsub : Θ '' D ⊆ F := by
    rintro b ⟨δ, hδ, rfl⟩
    obtain ⟨hIn, hx⟩ := hkey δ hδ
    rw [hΘ δ hδ]
    refine ⟨hIn, fun m => ?_⟩
    show _ = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.w m))
    rw [evalAt_map_tower_eq_taylorPoint_sub Y E' hwb hYb hIn m, evalAt_map_tower_eq_taylorPoint_sub Y E' hwb hYb ha m]
    obtain ⟨hcg, hxe⟩ := hx (w m) (hwb m)
    rw [← hxe]
    have : extendVarsBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m)) hcg = extendVarsBounded L (w m) (hwb m) := Subtype.ext (by
      simp only [extendVarsBounded]; rw [comp_invariantCoordinate_eq_self hP hst hdeck hδ m])
    rw [this]
  have hinj : Set.InjOn Θ D := by
    intro δ hδ δ' hδ' h
    rw [hΘ δ hδ, hΘ δ' hδ'] at h
    exact eq_of_deformedPoint_eq Y E' ha _ _ h
  have himg : Θ '' D = F := by
    have hfin : (Θ '' D).Finite := Set.finite_of_encard_eq_coe (by rw [hinj.encard_image, hDc])
    exact hfin.eq_of_subset_of_encard_le hsub (by rw [hFc, hinj.encard_image, hDc])
  have ha'F : a' ∈ F := ⟨ha', fun m => (heq m).symm⟩
  rw [← himg] at ha'F
  obtain ⟨δ, hδ, hδa'⟩ := ha'F
  refine ⟨δ, hδ, fun g f f' hg hf hf' => ?_⟩
  obtain ⟨-, hx⟩ := hkey δ hδ
  obtain ⟨hcg, hxe⟩ := hx g hg
  have ef : f = extendVarsBounded L g hg := Subtype.ext hf
  have ef' : f' = extendVarsBounded L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g) hcg := Subtype.ext hf'
  rw [ef, ef', hxe, ← hδa', hΘ δ hδ]

end Desingularization.SemistableReduction.AffinoidFrames
