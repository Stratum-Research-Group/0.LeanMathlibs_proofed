import Foliation.AllRanks.Resolution.RestrictionFieldTransferGenerators

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

section Req
variable {M M' : Type u} [CommRing M] [CommRing M'] {Δ : DerivationDatum M} {Δ' : DerivationDatum M'}
  (ci : BlowupChartData M Δ.rank) (ciM : BlowupChartData M' Δ'.rank)

lemma blowupChart_R_eq_map_of_restriction (π : M →+* M') (hs : Function.Surjective π) (hR' : Δ'.ideal = Δ.ideal.map π)
    (hw : ciM.denominator = ci.denominator) (hw1 : 1 ≤ ci.denominator) (hRJ : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1)
    (τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway) (hτι : ∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f))
    (hτsp : ∀ n, τL (ci.radicalZpow n) = ciM.radicalZpow n)
    (τ : ci.chartRing →+* ciM.chartRing) (hτ : ∀ m, (τ m : ciM.AdjoinRadicalAway) = τL m)
    (D1 : DerivationDatum ci.chartRing) (D1M : DerivationDatum ciM.chartRing) (hR1 : D1.ideal = ci.chartIdeal Δ) (hRM : D1M.ideal = ciM.chartIdeal Δ') :
    D1M.ideal = D1.ideal.map τ := by
  rw [hRM, hR1, BlowupChartData.chartIdeal, BlowupChartData.chartIdeal, Ideal.map_span]
  congr 1
  ext m'
  constructor
  · rintro ⟨f', hf', hm'⟩
    rw [hR', Ideal.mem_map_iff_of_surjective π hs] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    have hmem : ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ)) ∈ ci.chartRing := BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr_of_eq_mul ci hw1 (by simp) (hRJ f hf)
    refine ⟨⟨_, hmem⟩, ⟨f, hf, rfl⟩, ?_⟩
    apply Subtype.ext
    rw [hτ, hm']
    simp only [_root_.map_mul, hτι, hτsp, hw]
  · rintro ⟨m, ⟨f, hf, hm⟩, rfl⟩
    refine ⟨π f, ?_, ?_⟩
    · rw [hR']; exact Ideal.mem_map_of_mem π hf
    · rw [hτ, hm]
      simp only [_root_.map_mul, hτι, hτsp, hw]

end Req

section rho
variable {M M' : Type u} [CommRing M] [CommRing M'] {Δ : DerivationDatum M} {Δ' : DerivationDatum M'}
  (ci : BlowupChartData M Δ.rank) (ciM : BlowupChartData M' Δ'.rank)
  (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
  (hdecM : ∀ η : Fin Δ'.rank → M', ∃! cd : (Fin ciM.numContacts → M') × (Fin ciM.complementRank → M'),
      η = ∑ l, cd.1 l • ciM.transversalField l + ∑ t, cd.2 t • ciM.β t)
  (h0 : 0 < ci.numContacts) (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway)
  (D1 : DerivationDatum ci.chartRing) (D1M : DerivationDatum ciM.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank) (hM : D1M.rank = ciM.numContacts + ciM.complementRank)

def blowupChartTransfer (η : Fin D1.rank → ci.chartRing) : Fin D1M.rank → ciM.chartRing :=
  blowupCoordsOfField ciM D1M hdecM hM (transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η))

variable (hmem : ∀ η : Fin D1.rank → ci.chartRing, transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η) ∈ ciM.chartFields)
include hmem

lemma blowupFieldOfCoords_blowupChartTransfer (η : Fin D1.rank → ci.chartRing) :
    blowupFieldOfCoords ciM D1M hM (blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η) =
      transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η) :=
  blowupFieldOfCoords_blowupCoordsOfField ciM D1M hdecM hM _ (hmem η)

lemma blowupChartTransfer_smul_add (τ : ci.chartRing →+* ciM.chartRing) (hτ : ∀ m, (τ m : ciM.AdjoinRadicalAway) = τL m) (f : ci.chartRing)
    (η ζ : Fin D1.rank → ci.chartRing) :
    blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM (f • η + ζ) =
      τ f • blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η + blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM ζ := by
  have sp := blowupFieldOfCoords_blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem
  apply blowupFieldOfCoords_inj ciM D1M hdecM hM
  rw [blowupFieldOfCoords_add, blowupFieldOfCoords_smul, sp, sp, sp, blowupFieldOfCoords_add, blowupFieldOfCoords_smul, transferFieldDropFirst_add, transferFieldDropFirst_smul, hτ]

lemma blowupChartTransfer_smul (τ : ci.chartRing →+* ciM.chartRing) (hτ : ∀ m, (τ m : ciM.AdjoinRadicalAway) = τL m) (f : ci.chartRing)
    (η : Fin D1.rank → ci.chartRing) :
    blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM (f • η) =
      τ f • blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η := by
  have sp := blowupFieldOfCoords_blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem
  apply blowupFieldOfCoords_inj ciM D1M hdecM hM
  rw [blowupFieldOfCoords_smul, sp, sp, blowupFieldOfCoords_smul, transferFieldDropFirst_smul, hτ]

lemma blowupChartTransfer_act {v : List ℚ} (hH : ci.ChartHypotheses Δ rfl v) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)
    (DtM : Fin Δ'.rank → IntDerivation ciM.AdjoinRadicalAway) (hE : ci.IsActionExtension Δ rfl Dt) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (hτx : τL (ci.chartContact ⟨0, h0⟩) = 0)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hDM : ∀ i f, ((D1M.derivation i f : ciM.chartRing) : ciM.AdjoinRadicalAway) = ciM.actionLocal DtM (ciM.chartBasis (Fin.cast hM i)) (f : ciM.AdjoinRadicalAway))
    (htact : ∀ g ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ z,
      τL (ci.actionLocal Dt (ci.fieldToLocal g) z) = ciM.actionLocal DtM (ciM.fieldToLocal (ρ g)) (τL z))
    (τ : ci.chartRing →+* ciM.chartRing) (hτ : ∀ m, (τ m : ciM.AdjoinRadicalAway) = τL m)
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (η : Fin D1.rank → ci.chartRing) (hη : η ∈ D1.fieldsVanishingOn [⟨_, hx⟩]) (f : ci.chartRing) :
    D1M.action (blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η) (τ f) = τ (D1.action η f) := by
  have sp := blowupFieldOfCoords_blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem
  apply Subtype.ext
  rw [datum_act_eq_actionLocal_blowupFieldOfCoords ciM D1M DtM hM hDM, sp, hτ, hτ, datum_act_eq_actionLocal_blowupFieldOfCoords ci D1 Dt h hD,
    transferFieldDropFirst_actionLocal ci ciM hdec h0 ρ τL Dt DtM hH htact _
      (laurentChartTransfer_firstAdaptedCoord_blowupFieldOfCoords_eq_zero ci ciM hdec h0 τL Dt hH hE ha hτx D1 h hD hx η hη)]

lemma blowupChartTransfer_brk {v : List ℚ} (hH : ci.ChartHypotheses Δ rfl v) (hD0 : Δ.IsLieDatum) (π : M →+* M')
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (DtM : Fin Δ'.rank → IntDerivation ciM.AdjoinRadicalAway)
    (hE : ci.IsActionExtension Δ rfl Dt) (hEM : ciM.IsActionExtension Δ' rfl DtM)
    (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
      ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    (hτι : ∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f))
    (hbrk : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ (Δ.bracket η ζ) = Δ'.bracket (ρ η) (ρ ζ))
    (htact : ∀ g ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ z,
      τL (ci.actionLocal Dt (ci.fieldToLocal g) z) = ciM.actionLocal DtM (ciM.fieldToLocal (ρ g)) (τL z))
    (ha : ci.invariant ⟨0, h0⟩ = 1) (hτx : τL (ci.chartContact ⟨0, h0⟩) = 0)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hbr : ∀ i j, ci.bracketLocal Δ rfl Dt (ci.chartBasis (Fin.cast h i)) (ci.chartBasis (Fin.cast h j)) =
      ∑ l, ((D1.structConst i j l : ci.chartRing) : ci.AdjoinRadicalAway) • ci.chartBasis (Fin.cast h l))
    (hDM : ∀ i f, ((D1M.derivation i f : ciM.chartRing) : ciM.AdjoinRadicalAway) = ciM.actionLocal DtM (ciM.chartBasis (Fin.cast hM i)) (f : ciM.AdjoinRadicalAway))
    (hbrM : ∀ i j, ciM.bracketLocal Δ' rfl DtM (ciM.chartBasis (Fin.cast hM i)) (ciM.chartBasis (Fin.cast hM j)) =
      ∑ l, ((D1M.structConst i j l : ciM.chartRing) : ciM.AdjoinRadicalAway) • ciM.chartBasis (Fin.cast hM l))
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (η : Fin D1.rank → ci.chartRing) (hη : η ∈ D1.fieldsVanishingOn [⟨_, hx⟩])
    (ζ : Fin D1.rank → ci.chartRing) (hζ : ζ ∈ D1.fieldsVanishingOn [⟨_, hx⟩]) :
    blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM (D1.bracket η ζ) =
      D1M.bracket (blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η)
        (blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM ζ) := by
  have sp := blowupFieldOfCoords_blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem
  apply blowupFieldOfCoords_inj ciM D1M hdecM hM
  rw [blowupFieldOfCoords_datum_brk ciM D1M DtM hM hDM hbrM, sp, sp, sp, blowupFieldOfCoords_datum_brk ci D1 Dt h hD hbr,
    transferFieldDropFirst_bracketLocal ci ciM hdec h0 ρ τL π Dt DtM hH hD0 hE hEM hsemi hτι hbrk htact _ _
      (laurentChartTransfer_firstAdaptedCoord_blowupFieldOfCoords_eq_zero ci ciM hdec h0 τL Dt hH hE ha hτx D1 h hD hx η hη)
      (laurentChartTransfer_firstAdaptedCoord_blowupFieldOfCoords_eq_zero ci ciM hdec h0 τL Dt hH hE ha hτx D1 h hD hx ζ hζ)]

omit hmem in
lemma blowupChartTransfer_surjOn_G {v v' : List ℚ} (hH : ci.ChartHypotheses Δ rfl v) (hHM : ciM.ChartHypotheses Δ' rfl v')
    (hw : ciM.denominator = ci.denominator) (π : M →+* M') (hs : Function.Surjective π)
    (hJ : ∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π)
    (hact : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f, Δ'.action (ρ η) (π f) = π (Δ.action η f))
    (honto : ∀ η' : Fin Δ'.rank → M', ∃ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ η = η')
    (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
      ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    (hτι : ∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f)) (hτs : τL ci.radical = ciM.radical)
    (hτsp : ∀ n, τL (ci.radicalZpow n) = ciM.radicalZpow n)
    (hontoτ : ∀ m' ∈ ciM.chartRing, ∃ m ∈ ci.chartRing, τL m = m')
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hE : ci.IsActionExtension Δ rfl Dt) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (hτx : τL (ci.chartContact ⟨0, h0⟩) = 0)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (η' : Fin D1M.rank → ciM.chartRing) :
    ∃ η ∈ D1.fieldsVanishingOn [⟨_, hx⟩], blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η = η' := by
  have hl := fun m : Fin D1M.rank => exists_transferFieldDropFirst_blowupFieldOfCoords_eq_chartBasis ci ciM hdec h0 ρ τL π hH hHM hw hs hJ hact honto hsemi
    hτι hτs hτsp D1 h (Fin.cast hM m)
  choose η0 hη0 using hl
  have hu : ∀ m, ∃ u : ci.chartRing, τL (u : ci.AdjoinRadicalAway) = (η' m : ciM.AdjoinRadicalAway) := by
    intro m
    obtain ⟨u, hu, e⟩ := hontoτ _ (η' m).2
    exact ⟨⟨u, hu⟩, e⟩
  choose u hu using hu
  have hP1 : transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h (∑ m, u m • η0 m)) = blowupFieldOfCoords ciM D1M hM η' := by
    rw [blowupFieldOfCoords_sum_smul, transferFieldDropFirst_sum]
    simp only [transferFieldDropFirst_smul, hη0, hu]
    rfl
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin D1.rank, i0 = Fin.cast h.symm (firstWeightedIndex ci h0) := ⟨_, rfl⟩
  have hs0 : transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h (Pi.single i0 1)) = 0 := by
    rw [transferFieldDropFirst_blowupFieldOfCoords]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = firstWeightedIndex ci h0
    · rw [hj, transferredBasisField_firstWeightedIndex, smul_zero]
    · have hne : Fin.cast h.symm j ≠ i0 := by
        intro e
        apply hj
        have := congrArg (Fin.cast h) (e.trans hi0)
        simpa using this
      rw [Pi.single_eq_of_ne hne]
      simp
  have he1 : τL ((D1.action (Pi.single i0 1) ⟨_, hx⟩ : ci.chartRing) : ci.AdjoinRadicalAway) = 1 := by
    rw [act_piSingle_one_eq_D', hD]
    obtain ⟨m, _, hm⟩ := actionLocal_chartBasis_zero_x'_zero_eq_one_sub Dt hH hE h0 ha
    have hc : Fin.cast h i0 = Fin.castAdd ci.complementRank ⟨0, h0⟩ := by rw [hi0]; rfl
    rw [hc, show (((⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing)) : ci.AdjoinRadicalAway) = ci.chartContact ⟨0, h0⟩ from rfl, hm, _root_.map_sub,
      _root_.map_one, _root_.map_mul, _root_.map_mul, hτx, mul_zero, zero_mul, sub_zero]
  refine ⟨D1.action (Pi.single i0 1) ⟨_, hx⟩ • (∑ m, u m • η0 m) -
    D1.action (∑ m, u m • η0 m) ⟨_, hx⟩ • Pi.single i0 1, ?_, ?_⟩
  · rw [mem_G_singleton_iff_act_eq_zero, act_sub_left, act_smul_left, act_smul_left]
    ring
  · unfold blowupChartTransfer
    rw [blowupFieldOfCoords_sub, blowupFieldOfCoords_smul, blowupFieldOfCoords_smul, transferFieldDropFirst_sub, transferFieldDropFirst_smul, transferFieldDropFirst_smul, hs0, he1, one_smul, smul_zero,
      sub_zero, hP1, blowupCoordsOfField_blowupFieldOfCoords]

lemma blowupChartTransfer_eq_zero_iff {v : List ℚ} (hH : ci.ChartHypotheses Δ rfl v) (π : M →+* M') (hs : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {ci.contact ⟨0, h0⟩})
    (honto : ∀ η' : Fin Δ'.rank → M', ∃ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ η = η')
    (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
      ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    (hkerρ : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ η = 0 ↔ ∃ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], η = ci.contact ⟨0, h0⟩ • ζ)
    (hτs : τL ci.radical = ciM.radical)
    (hkerτ : ∀ m ∈ ci.chartRing, (τL m = 0 ↔ ∃ n : ℕ, ∃ y ∈ ci.chartRing, ci.radical ^ n * m = ci.chartContact ⟨0, h0⟩ * y))
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hE : ci.IsActionExtension Δ rfl Dt) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (τ : ci.chartRing →+* ciM.chartRing) (hτ : ∀ m, (τ m : ciM.AdjoinRadicalAway) = τL m) (hτx : τL (ci.chartContact ⟨0, h0⟩) = 0)
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (η : Fin D1.rank → ci.chartRing) (hη : η ∈ D1.fieldsVanishingOn [⟨_, hx⟩]) :
    blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM η = 0 ↔
      ∃ n : ℕ, ∃ ζ ∈ D1.fieldsVanishingOn [⟨_, hx⟩], ci.radicalInChart ^ n • η = (⟨_, hx⟩ : ci.chartRing) • ζ := by
  have sp := blowupFieldOfCoords_blowupChartTransfer ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem
  have hsM : ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical := rfl
  have hX : (((⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing)) : ci.AdjoinRadicalAway) = ci.chartContact ⟨0, h0⟩ := rfl
  constructor
  · intro h1
    have hP0 : transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η) = 0 := by rw [← sp, h1, blowupFieldOfCoords_zero]
    rw [transferFieldDropFirst_blowupFieldOfCoords] at hP0
    have hex : ∀ j, ∃ n : ℕ, ∃ y : ci.chartRing,
        ci.radical ^ n * (η (Fin.cast h.symm j) : ci.AdjoinRadicalAway) = ci.chartContact ⟨0, h0⟩ * y := by
      intro j
      by_cases hj : j = firstWeightedIndex ci h0
      · subst hj
        have hv := blowupCoord_firstWeightedIndex_mul_kummerRootPow ci hdec h0 Dt hH hE ha D1 h hD hx η hη
        have hu : ci.actionLocal Dt (blowupFieldOfCoords ci D1 h η) (ci.radical ^ ci.denominator) ∈ ci.chartRing :=
          (actionLocal_chartFields_preserves_chartRing_and_radical_dvd Dt hH hE _ (blowupFieldOfCoords_mem_chartFields ci D1 h η)).1 _ (pow_mem ci.radical_mem_chartRing _)
        exact ⟨ci.denominator, ⟨_, hu⟩, by rw [mul_comm]; exact hv⟩
      · have h2 := eq_zero_of_sum_smul_transferredBasisField_eq_zero ci ciM hdec h0 ρ π hH hs hker honto hsemi hkerρ _ hP0 j hj
        rw [_root_.map_mul, _root_.map_pow, hτs] at h2
        have h3 := ((BlowupChartRing.isUnit_radical ciM).pow _).mul_left_eq_zero.1 h2
        obtain ⟨n, y, hy, e⟩ := (hkerτ _ (η _).2).1 h3
        exact ⟨n, ⟨y, hy⟩, e⟩
    choose n y hy using hex
    obtain ⟨Nn, hNn⟩ : ∃ Nn, Nn = ∑ j, n j := ⟨_, rfl⟩
    have hle : ∀ j, n j ≤ Nn := by
      intro j; rw [hNn]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    obtain ⟨ζ, hζd⟩ : ∃ ζ : Fin D1.rank → ci.chartRing,
        ∀ i, ζ i = ci.radicalInChart ^ (Nn - n (Fin.cast h i)) * y (Fin.cast h i) := ⟨_, fun _ => rfl⟩
    have hζe : ci.radicalInChart ^ Nn • η = (⟨_, hx⟩ : ci.chartRing) • ζ := by
      funext i
      apply Subtype.ext
      have e := hy (Fin.cast h i)
      have hp : ci.radical ^ Nn = ci.radical ^ (Nn - n (Fin.cast h i)) * ci.radical ^ n (Fin.cast h i) := by
        rw [← pow_add, Nat.sub_add_cancel (hle _)]
      simp only [Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hsM, hζd]
      rw [hp, mul_assoc, show (η i : ci.AdjoinRadicalAway) = (η (Fin.cast h.symm (Fin.cast h i)) : ci.AdjoinRadicalAway) from rfl, e]
      ring
    have hζG : ζ ∈ D1.fieldsVanishingOn [⟨_, hx⟩] := by
      rw [mem_G_singleton_iff_act_eq_zero]
      apply x'_zero_mul_eq_zero_chartRing Δ ci v hH h0
      have h5 := congrArg (fun V => D1.action V ⟨_, hx⟩) hζe
      simp only [act_smul_left] at h5
      rw [(mem_G_singleton_iff_act_eq_zero D1 _ η).1 hη, mul_zero] at h5
      have h6 := congrArg (fun z : ci.chartRing => (z : ci.AdjoinRadicalAway)) h5
      simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero] at h6
      exact h6.symm
    exact ⟨Nn, ζ, hζG, hζe⟩
  · rintro ⟨n, ζ, _, hne⟩
    have h1 := blowupChartTransfer_smul ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem τ hτ (ci.radicalInChart ^ n) η
    rw [hne, blowupChartTransfer_smul ci ciM hdec hdecM h0 ρ τL D1 D1M h hM hmem τ hτ] at h1
    have hτX : τ ⟨_, hx⟩ = 0 := by
      apply Subtype.ext
      rw [hτ, hX, hτx, ZeroMemClass.coe_zero]
    rw [hτX, zero_smul] at h1
    funext m
    apply Subtype.ext
    have h2 := congrArg (fun V => ((V m : ciM.chartRing) : ciM.AdjoinRadicalAway)) h1
    simp only [_root_.map_pow, Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      Pi.zero_apply, ZeroMemClass.coe_zero, hτ, hsM, hτs] at h2
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
    exact ((BlowupChartRing.isUnit_radical ciM).pow n).mul_right_eq_zero.1 h2.symm

end rho

end

end Foliation.AllRanks.Resolution

end
