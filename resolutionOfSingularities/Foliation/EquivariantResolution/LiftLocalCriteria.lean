import Foliation.EquivariantResolution.ExtractionStatements
import Foliation.EquivariantResolution.DerivationLiftLocalIso
import Foliation.EquivariantResolution.EquivariantHypothesisOfSteps
import Foliation.EquivariantResolution.MarkedPreservation

universe u

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem sectionsAlgebraMap_restrict (k : Type u) [CommRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens}
    (h : V ≤ U) (c : k) :
    (X.presheaf.map (homOfLE h).op).hom (Hironaka.sectionsAlgebraMap k p U c) =
      Hironaka.sectionsAlgebraMap k p V c := by
  simp only [Hironaka.sectionsAlgebraMap_eq]
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_map]

theorem existsLiftWithPullbackStructMap : ExistsLiftWithPullbackStructMap.{u} := by
  intro k _ X Y p q f θ θY hL
  refine ⟨{ der := θY.der
            isDerivation := fun V => (derivation_exists_iff_isElementaryDerivation _ _).mpr ⟨(θY.isElementaryDerivation_der V).1, (θY.isElementaryDerivation_der V).2.1, fun c => ?_⟩
            map_restrict := θY.map_restrict }, rfl⟩
  apply sections_ext_of_locally_eq
  intro y hy
  obtain ⟨U, hyU, -⟩ := exists_affineOpen_mem_le (show f.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨W, hyW, hW⟩ := exists_affineOpen_mem_le (show y ∈ V.1 ⊓ f ⁻¹ᵁ U.1 from ⟨hy, hyU⟩)
  have hWV : W.1 ≤ V.1 := hW.trans inf_le_left
  have hWU : W.1 ≤ f ⁻¹ᵁ U.1 := hW.trans inf_le_right
  refine ⟨W.1, hWV, hyW, ?_⟩
  rw [← θY.map_restrict V W hWV, sectionsAlgebraMap_restrict, ← appLE_sectionsAlgebraMap k p f hWU c, hL U W hWU, (θ.isElementaryDerivation_der U).2.2 c,
    map_zero, map_zero]

theorem isLiftOfOpenCoverSource : IsLiftOfOpenCoverSource.{u} := by
  intro k _ X Y p q g θ Θ hloc U V hV a
  apply sections_ext_of_locally_eq
  intro y hy
  obtain ⟨Z, j, hj, r, θZ, ⟨z, rfl⟩, hZΘ, hZθ⟩ := hloc y
  haveI := hj
  obtain ⟨W', hzW', hW'⟩ := exists_affineOpen_mem_le (show z ∈ j ⁻¹ᵁ V.1 from hy)
  let W : Y.affineOpens := ⟨j ''ᵁ W'.1, W'.2.image_of_isOpenImmersion j⟩
  have hWV : W.1 ≤ V.1 := image_le_of_le_preimage j hW'
  refine ⟨W.1, hWV, ⟨z, hzW', rfl⟩, ?_⟩
  rw [← Θ.map_restrict V W hWV, presheafMap_appLE, presheafMap_appLE]
  have e : W'.1 ≤ j ⁻¹ᵁ W.1 := (j.preimage_image_eq W'.1).ge
  have hinj : Function.Injective (j.appLE W.1 W'.1 e).hom := by
    have : j.appLE W.1 W'.1 e = (j.appIso W'.1).hom := by rw [Scheme.Hom.appIso_hom']
    rw [this]
    exact (ConcreteCategory.bijective_of_isIso (j.appIso W'.1).hom).1
  apply hinj
  have hWU : W.1 ≤ g ⁻¹ᵁ U.1 := hWV.trans hV
  rw [← hZΘ W W' e, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, hZθ U W' _ a,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

theorem isLiftOfGlobalSectionsAffine : IsLiftOfGlobalSectionsAffine.{u} := by
  intro k _ X Y _ _ p q f θ θY hT U V hV a
  let Xt : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let Yt : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  apply sections_ext_of_locally_eq
  intro y hy
  obtain ⟨h, hhU, hyh⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨f.base y, hV hy⟩ trivial
  let D : X.affineOpens := ⟨X.basicOpen h, (isAffineOpen_top X).basicOpen h⟩
  obtain ⟨V', hyV', hV'⟩ := exists_affineOpen_mem_le (show y ∈ V.1 ⊓ f ⁻¹ᵁ D.1 from ⟨hy, hyh⟩)
  have hV'V : V'.1 ≤ V.1 := hV'.trans inf_le_left
  have hV'D : V'.1 ≤ f ⁻¹ᵁ D.1 := hV'.trans inf_le_right
  have hDU : D.1 ≤ U.1 := hhU
  refine ⟨V'.1, hV'V, hyV', ?_⟩
  rw [← θY.map_restrict V V' hV'V, presheafMap_appLE, presheafMap_appLE, ← appLE_presheafMap_homOfLE f hDU hV'D, ← appLE_presheafMap_homOfLE f hDU hV'D,
    ← θ.map_restrict U D hDU]

  have hDt : D.1 ≤ Xt.1 := le_top
  let ι := (X.presheaf.map (homOfLE hDt).op).hom
  let ρ := (f.appLE D.1 V'.1 hV'D).hom
  have htop : ∀ s : Γ(X, ⊤), (f.appLE ⊤ V'.1 (hV'D.trans (fun _ _ => trivial))).hom s =
      (Y.presheaf.map (homOfLE (le_top : V'.1 ≤ Yt.1)).op).hom (f.appTop s) := by
    intro s
    rw [← CommRingCat.comp_apply]
    rfl
  refine der_ext_of_localization ι ρ (Submonoid.powers h) ?_ ?_ (fun z => θY.der V' (ρ z)) (fun z => ρ (θ.der D z))
    ?_ ?_ ?_ _
  · intro z
    letI : Algebra Γ(X, ⊤) Γ(X, X.basicOpen h) := ι.toAlgebra
    haveI : IsLocalization.Away h Γ(X, X.basicOpen h) := (isAffineOpen_top X).isLocalization_basicOpen h
    obtain ⟨⟨a', m, hm⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨a', m, hm, hz⟩
  · intro m hm
    obtain ⟨n, rfl⟩ := hm
    rw [map_pow]
    exact (RingedSpace.isUnit_res_basicOpen X.toRingedSpace h).pow n
  · intro x y
    rw [map_mul, (θY.isElementaryDerivation_der V').2.1]
  · intro x y
    rw [(θ.isElementaryDerivation_der D).2.1, map_add, map_mul, map_mul]
  · intro s
    show θY.der V' ((f.appLE D.1 V'.1 hV'D).hom ((X.presheaf.map (homOfLE hDt).op).hom s)) =
      (f.appLE D.1 V'.1 hV'D).hom (θ.der D ((X.presheaf.map (homOfLE hDt).op).hom s))
    rw [θ.map_restrict Xt D hDt, appLE_presheafMap_homOfLE, appLE_presheafMap_homOfLE, htop, htop, θY.map_restrict Yt V' le_top, hT s]

theorem isLift_blowupSeqDown {k : Type u} [Field k] {X : Scheme.{u}} {s : BlowupSeq X}
    {q : ∀ i : ℕ, s.obj i ⟶ Spec (CommRingCat.of k)} {θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (q i)}
    (hstep : ∀ i, i < s.length → (θs (i + 1)).IsLift (s.blowupMap i) (θs i)) {a : ℕ} :
    ∀ {b : ℕ} (hab : a ≤ b), b ≤ s.length → (θs b).IsLift (s.down hab) (θs a) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    intro _
    have hid : s.down (le_refl a) = 𝟙 (s.obj a) := by
      rw [BlowupSeq.down_def]
      exact s.tower.map_id (Opposite.op a)
    rw [hid]
    exact isLift_derivationIdComp_id _ (θs a)
  | succ b hab ih =>
    intro hb
    have e : s.down (hab.trans (Nat.le_succ b)) = s.blowupMap b ≫ s.down hab := by
      rw [BlowupSeq.blowupMap_eq_down, s.down_trans]
    rw [e]
    exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ (ih (le_trans (Nat.le_succ b) hb)) (hstep b hb)

theorem liftsAlongPrune : LiftsAlongPrune.{u} := by
  intro k _ X s p θ ⟨θs, h0, hstep⟩
  have hsm : ∀ j, s.prune.structMap j ≫ p = s.structMap (s.retained j) ≫ p := fun j =>
    congrArg (· ≫ p) (s.prune_structMap_eq j)
  have hstep' : ∀ i, i < s.length → (θs (i + 1)).IsLift (s.blowupMap i) (θs i) := fun i hi => (hstep i hi).2
  refine ⟨fun j => withStructMap (hsm j) (θs (s.retained j)), ?_, fun j hj => ⟨?_, ?_⟩⟩
  · show (θs (s.retained 0)).IsLift s.prune.isoZero.hom θ
    rw [s.prune_isoZero, s.prunedIsoZero_hom]
    show (θs (s.retained 0)).IsLift (s.down (Nat.zero_le _) ≫ s.isoZero.hom) θ
    exact derivationLiftComp k _ _ _ _ _ _ _ _ _ _ _ h0
      (isLift_blowupSeqDown hstep' (Nat.zero_le _) (s.retained_le_length (Nat.zero_le _)))
  · exact (hstep (s.retained j) (s.retained_lt_length hj)).1
  · show (θs (s.retained (j + 1))).IsLift (s.prune.blowupMap j) (θs (s.retained j))
    rw [s.prune_blowupMap]
    exact isLift_blowupSeqDown hstep' _ (s.retained_le_length (Nat.succ_le_of_lt hj))

end Foliation.EquivariantResolution
