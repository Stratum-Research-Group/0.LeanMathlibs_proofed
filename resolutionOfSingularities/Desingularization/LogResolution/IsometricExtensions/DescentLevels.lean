import Desingularization.LogResolution.IsometricExtensions.BaseChangeBaseMap
import Desingularization.LogResolution.IsometricExtensions.SeparatingBasis
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement Desingularization.LogResolution.FiberSystems.BaseChangeMap

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsFlatDescentLevel {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hFT : FlatteningTower k p) (hTangentIsHomogeneousPolydisc : TangentIsHomogeneousPolydisc k p) (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hTL : TowerProperties.{u} p) :
    DeckTransformations.ExistsFlatDescentLevel k p := by
  intro K P _ _ _ _ _ v Gd η hv hth hη hSm n t j hj S hP ht hfin
  obtain ⟨G⟩ := hGaussField j P hP
  obtain ⟨β, hβ, hH⟩ := hTangentIsHomogeneousPolydisc K P v Gd η hv hth hη hSm n t j hj S G hP (SeparatingBasis.isSeparatingBasis_of_isPBasis ht)
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hFib : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite := hfin.subset fun a ha =>
    ⟨inOpenUnitPolydisc_zero, ha.1, fun m => by rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, ← hβ m]; exact (ha.2 m).symm⟩
  obtain ⟨r, w, β', hT, hfac, -, hinj⟩ := hFT j P G β hH hFib
  have hTL' := hTL j P hMx r w hT
  have hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hTL'.1.1
  have hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β' m).2
  have hfac' : ∀ m, DeckTransformations.baseMap S hj m = subst w (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => by
    rw [← hβ m]; exact hfac m
  refine ⟨w, fun m => (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hTL'.1, ⟨r, hT⟩, fun m => ⟨hb m, hfac' m⟩, ?_, ?_⟩
  · intro a a' ha ha'
    show _ ↔ DeckTransformations.SameBetaValues S hj a a'
    have hinjP : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) → a = a' :=
      fun a a' ha ha' h => hinj P (RingHom.id P) (fun _ => rfl) a a' ha ha' (by simpa using h)
    rw [forall_evalTsum_eq_iff_forall_evalTsum_subst_eq w _ hw hb hinjP ha ha']
    constructor
    · intro h
      exact ⟨ha, ha', fun m => by rw [hfac' m]; exact h m⟩
    · rintro ⟨-, -, h⟩ m
      rw [← hfac' m]
      exact h m
  · intro E S' hBC a a' ha ha'
    show _ ↔ DeckTransformations.SameBetaValues S' hj a a'
    have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    have hw' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (E.i : P →+* E.Q) (w m)) ∧
        constantCoeff (map (E.i : P →+* E.Q) (w m)) = 0 := fun m =>
      ⟨fun I => by rw [MvPowerSeries.coeff_map, hi]; exact (hw m).1 I, by
        rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,
          (hw m).2, map_zero]⟩
    have hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => by
      obtain ⟨B, hB⟩ := hb m
      exact ⟨B, fun I => by rw [MvPowerSeries.coeff_map, hi]; exact hB I⟩
    have hbeta : ∀ m, DeckTransformations.baseMap S' hj m = subst (fun l => map (E.i : P →+* E.Q) (w l))
        (map (E.i : P →+* E.Q) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => by
      rw [baseMap_eq_map_of_isBaseChange S hj E S' hBC m, hfac' m,
        map_subst (hasSubst_of_constantCoeff_zero fun l => (hw l).2)]
    rw [forall_evalTsum_eq_iff_forall_evalTsum_subst_eq _ _ hw' hb' (hinj E.Q (E.i : P →+* E.Q) hi) ha ha']
    constructor
    · intro h
      exact ⟨ha, ha', fun m => by rw [hbeta m]; exact h m⟩
    · rintro ⟨-, -, h⟩ m
      rw [← hbeta m]
      exact h m

theorem existsInvariantDescentLevel {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hQuotientIsTower : QuotientIsTower k p) (hIB : InvariantsBaseChange.{u} p) (hTL : TowerProperties.{u} p) : DeckTransformations.ExistsInvariantDescentLevel k p := by
  intro K P _ _ _ _ _ v Gd η hv hth hη hSm n t j hj S hP ht hDF hfin
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  set Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {δ | DeckTransformations.IsDeckTransformation S hj δ} with hΔ
  have hid : (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ := isDeckTransformation_X S hj
  obtain ⟨δ₀, hδ₀, hmax⟩ := Set.exists_max_image Δ DeckTransformations.displacement hfin ⟨_, hid⟩
  have hρ : DeckTransformations.displacement δ₀ < 1 := hDF.disp δ₀ hδ₀
  have hle : ∀ δ ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ DeckTransformations.displacement δ₀ := fun δ hδ m =>
    (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m).trans (hmax δ hδ)
  have hfree : IsFreeAutGroup Δ (DeckTransformations.displacement δ₀) :=
    { fin := hfin
      one := hid
      aut := fun δ hδ => ⟨hδ.1, hle δ hδ⟩
      mul := fun δ hδ δ' hδ' => hDF.mul δ δ' hδ hδ'
      free := fun δ hδ h0 => by
        have e : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ m)) = 0 :=
          funext fun m => by rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, h0 m]; rfl
        have hs := hDF.same δ hδ 0 inOpenUnitPolydisc_zero
        rw [e] at hs
        obtain ⟨δ₁, -, hu⟩ := hDF.ex 0 0 hs
        have e1 : (0 : Fin j → P) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
          funext fun m => by rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]; simp
        rw [hu δ ⟨hδ, e.symm⟩, hu _ ⟨isDeckTransformation_X S hj, e1⟩] }
  have hset : {δ | DeckTransformations.IsDeckTransformation S hj δ ∧ DeckTransformations.displacement δ ≤ DeckTransformations.displacement δ₀} = Δ :=
    Set.ext fun δ => ⟨And.left, fun h => ⟨h, hmax δ h⟩⟩
  have hhom := hDF.hom (DeckTransformations.displacement δ₀)
  rw [hset] at hhom
  obtain ⟨r, w, hT, hcard, hinv, -⟩ := hQuotientIsTower j P hP (DeckTransformations.baseMap S hj) Δ _ hρ hfree hhom
  have hTL' := hTL j P hMx r w hT
  have hfac : ∀ m, ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ DeckTransformations.baseMap S hj m = subst w g := fun m =>
    (hinv _ (hasBoundedCoeffs_baseMap S hj m)).1 fun δ hδ => hδ.2.1 m
  choose β' hβb hβe using hfac
  have hIB' := hIB j P hMx Δ _ r w hρ hfree hT hcard hinv
  refine ⟨w, β', hTL'.1, ⟨r, hT⟩, fun m => ⟨hβb m, hβe m⟩, ?_, ?_⟩
  · intro a a' ha ha'
    show _ ↔ DeckTransformations.SameBlock S hj a a'
    have h := (hIB' P (RingHom.id P) hMx (fun _ => rfl)).2 a a' ha ha'
    simp only [map_id, RingHom.id_apply] at h
    rw [h]
    constructor
    · rintro ⟨δ, hδ, he⟩
      have hs := hDF.same δ hδ a ha
      have : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m)) = a' := funext fun m => (he m).symm
      rwa [this] at hs
    · intro hs
      obtain ⟨δ, ⟨hδ, he⟩, -⟩ := hDF.ex a a' hs
      exact ⟨δ, hδ, fun m => congrFun he m⟩
  · intro E S' hBC a a' ha ha'
    show _ ↔ DeckTransformations.SameBlock S' hj a a'
    have hMxQ : IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
    have hbc := hDF.bc E S' hBC
    rw [(hIB' E.Q (E.i : P →+* E.Q) hMxQ E.iso).2 a a' ha ha', hbc.2 a a']
    constructor
    · rintro ⟨δ, hδ, he⟩
      exact ⟨ha, _, (hbc.1 _).2 ⟨δ, hδ, rfl⟩, funext he⟩
    · rintro ⟨-, δ', hδ', he⟩
      obtain ⟨δ, hδ, rfl⟩ := (hbc.1 δ').1 hδ'
      exact ⟨δ, hδ, fun m => congrFun he m⟩

end Desingularization.LogResolution.FiberSystems
