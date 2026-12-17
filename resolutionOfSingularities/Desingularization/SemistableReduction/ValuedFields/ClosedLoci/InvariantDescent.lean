import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DeckTransformations
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement Desingularization.SemistableReduction.RegularModels.HullDynamics.SeparableFlatness

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem isFlat_baseChange {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hFT : flatTensor k p) (hStandardPropertyDatum : standardPropertyDatum k p) (hGlobalFrame : GlobalFrames.ExistsGlobalFrame k p) (hTL : towerOfExtensions.{u} p) :
    AffineSemistableModels.IsFlatChart k p := by
  intro K P _ _ _ _ _ v η hv hth hη n t j hj S hP ht hfin
  obtain ⟨G⟩ := hGlobalFrame j P hP
  obtain ⟨β, hβ, hH⟩ := hStandardPropertyDatum K P v η hv hth hη n t j hj S G hP ht
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMx : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hFib : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).Finite := hfin.subset fun a ha =>
    ⟨zero_mem_disk, ha.1, fun m => by rw [eval_zero_point, ← hβ m]; exact (ha.2 m).symm⟩
  obtain ⟨r, w, β', hT, hfac, -, hinj⟩ := hFT j P G β hH hFib
  have hTL' := hTL j P hMx r w hT
  have hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0 := hTL'.1.1
  have hb : ∀ m, IsBounded (β' m : series j P) := fun m => (G.O_eq _).1 (β' m).2
  have hfac' : ∀ m, AffineSemistableModels.beta S hj m = subst w (β' m : series j P) := fun m => by
    rw [← hβ m]; exact hfac m
  refine ⟨w, fun m => (β' m : series j P), hTL'.1, ⟨r, hT⟩, fun m => ⟨hb m, hfac' m⟩, ?_, ?_⟩
  · intro a a' ha ha'
    show _ ↔ AffineSemistableModels.pairing S hj a a'
    have hinjP : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' →
        (∀ m, evalAt a (β' m : series j P) = evalAt a' (β' m : series j P)) → a = a' :=
      fun a a' ha ha' h => hinj P (RingHom.id P) (fun _ => rfl) a a' ha ha' (by simpa using h)
    rw [flat_of_separable w _ hw hb hinjP ha ha']
    constructor
    · intro h; exact ⟨ha, ha', fun m => by rw [hfac' m]; exact h m⟩
    · rintro ⟨-, -, h⟩ m; rw [← hfac' m]; exact h m
  · intro E S' hBC a a' ha ha'
    show _ ↔ AffineSemistableModels.pairing S' hj a a'
    have : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    have hw' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map (E.i : P →+* E.Q) (w m)) ∧
        constantCoeff (map (E.i : P →+* E.Q) (w m)) = 0 := fun m =>
      ⟨fun I => by rw [coeff_map, hi]; exact (hw m).1 I, by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          (hw m).2, map_zero]⟩
    have hb' : ∀ m, IsBounded (map (E.i : P →+* E.Q) (β' m : series j P)) := fun m => by
      obtain ⟨B, hB⟩ := hb m; exact ⟨B, fun I => by rw [coeff_map, hi]; exact hB I⟩
    have hbeta : ∀ m, AffineSemistableModels.beta S' hj m = subst (fun l => map (E.i : P →+* E.Q) (w l))
        (map (E.i : P →+* E.Q) (β' m : series j P)) := fun m => by
      rw [baseChange_eq S hj E S' hBC m, hfac' m,
        map_subst (hasSubst_of_constantCoeff_zero fun l => (hw l).2)]
    rw [flat_of_separable _ _ hw' hb' (hinj E.Q (E.i : P →+* E.Q) hi) ha ha']
    constructor
    · intro h; exact ⟨ha, ha', fun m => by rw [hbeta m]; exact h m⟩
    · rintro ⟨-, -, h⟩ m; rw [← hbeta m]; exact h m

theorem invariants_descend {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hQuotientTower : quotientTower k p) (hIB : invariantBaseChange.{u} p) (hTL : towerOfExtensions.{u} p) : AffineSemistableModels.IsInvertibleChart k p := by
  intro K P _ _ _ _ _ v η hv hth hη n t j hj S hP ht hDF hfin
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMx : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  set Δ : Set (Fin j → series j P) := {δ | AffineSemistableModels.IsDeckTransformation S hj δ} with hΔ
  have hid : (fun m => (X m : series j P)) ∈ Δ := isDeckTransformation_X S hj
  obtain ⟨δ₀, hδ₀, hmax⟩ := Set.exists_max_image Δ AffineSemistableModels.supNorm hfin ⟨_, hid⟩
  have hρ : AffineSemistableModels.supNorm δ₀ < 1 := hDF.disp δ₀ hδ₀
  have hle : ∀ δ ∈ Δ, ∀ m, supNorm (δ m - X m) ≤ AffineSemistableModels.supNorm δ₀ := fun δ hδ m =>
    (le_ciSup (f := fun m => supNorm (δ m - X m)) (Set.finite_range _).bddAbove m).trans
      (hmax δ hδ)
  have hfree : FreeFiniteAction Δ (AffineSemistableModels.supNorm δ₀) :=
    { fin := hfin
      one := hid
      aut := fun δ hδ => ⟨hδ.1, hle δ hδ⟩
      mul := fun δ hδ δ' hδ' => hDF.mul δ δ' hδ hδ'
      free := fun δ hδ h0 => by
        have e : (fun m => evalAt (0 : Fin j → P) (δ m)) = 0 :=
          funext fun m => by rw [eval_zero_point, h0 m]; rfl
        have hs := hDF.same δ hδ 0 zero_mem_disk
        rw [e] at hs
        obtain ⟨δ₁, -, hu⟩ := hDF.ex 0 0 hs
        have e1 : (0 : Fin j → P) = fun m => evalAt 0 (X m : series j P) :=
          funext fun m => by rw [eval_zero_point]; simp
        rw [hu δ ⟨hδ, e.symm⟩, hu _ ⟨isDeckTransformation_X S hj, e1⟩] }
  have hset : {δ | AffineSemistableModels.IsDeckTransformation S hj δ ∧ AffineSemistableModels.supNorm δ ≤ AffineSemistableModels.supNorm δ₀} = Δ :=
    Set.ext fun δ => ⟨And.left, fun h => ⟨h, hmax δ h⟩⟩
  have hhom := hDF.hom (AffineSemistableModels.supNorm δ₀)
  rw [hset] at hhom
  obtain ⟨r, w, hT, hcard, hinv, -⟩ := hQuotientTower j P hP (AffineSemistableModels.beta S hj) Δ _ hρ hfree hhom
  have hTL' := hTL j P hMx r w hT
  have hfac : ∀ m, ∃ g, IsBounded g ∧ AffineSemistableModels.beta S hj m = subst w g := fun m =>
    (hinv _ (Desingularization.SemistableReduction.RegularModels.HullDynamics.SeparableFlatness.bounded S hj m)).1 fun δ hδ => hδ.2.1 m
  choose β' hβb hβe using hfac
  have hIB' := hIB j P hMx Δ _ r w hρ hfree hT hcard hinv
  refine ⟨w, β', hTL'.1, ⟨r, hT⟩, fun m => ⟨hβb m, hβe m⟩, ?_, ?_⟩
  · intro a a' ha ha'
    show _ ↔ AffineSemistableModels.IsInSameBlock S hj a a'
    have h := (hIB' P (RingHom.id P) hMx (fun _ => rfl)).2 a a' ha ha'
    simp only [map_id, RingHom.id_apply] at h
    rw [h]
    constructor
    · rintro ⟨δ, hδ, he⟩
      have hs := hDF.same δ hδ a ha
      have : (fun m => evalAt a (δ m)) = a' := funext fun m => (he m).symm
      rwa [this] at hs
    · intro hs
      obtain ⟨δ, ⟨hδ, he⟩, -⟩ := hDF.ex a a' hs
      exact ⟨δ, hδ, fun m => congrFun he m⟩
  · intro E S' hBC a a' ha ha'
    show _ ↔ AffineSemistableModels.IsInSameBlock S' hj a a'
    have hMxQ : IsMaximallyComplete E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
    have hbc := hDF.bc E S' hBC
    rw [(hIB' E.Q (E.i : P →+* E.Q) hMxQ E.iso).2 a a' ha ha', hbc.2 a a']
    constructor
    · rintro ⟨δ, hδ, he⟩
      exact ⟨ha, _, (hbc.1 _).2 ⟨δ, hδ, rfl⟩, funext he⟩
    · rintro ⟨-, δ', hδ', he⟩
      obtain ⟨δ, hδ, rfl⟩ := (hbc.1 δ').1 hδ'
      exact ⟨δ, hδ, fun m => congrFun he m⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics
