import Desingularization.SemistableReduction.PthRootSeries.MonomialPowExpansion
import Desingularization.SemistableReduction.OrthonormalFrames.IntegralityMultipliers
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.MonomialPowerDecomposition

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist Q]

lemma sphericallyComplete_fieldRange_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (hP : Desingularization.AbsorbingWords.SphericallyComplete P) :
    Desingularization.AbsorbingWords.SphericallyComplete i.fieldRange := by
  intro S hne hpair
  let e : P → i.fieldRange := fun a => ⟨i a, a, rfl⟩
  have hsurj : ∀ z : i.fieldRange, ∃ a, e a = z := by
    rintro ⟨z, a, rfl⟩
    exact ⟨a, rfl⟩
  have hdist : ∀ a b, dist (e a) (e b) = dist a b := by
    intro a b
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    show ‖i a - i b‖ = _
    rw [← map_sub, hi]
  let S' : Set (P × ℝ) := {q | (e q.1, q.2) ∈ S}
  have hne' : S'.Nonempty := by
    obtain ⟨⟨x, r⟩, hx⟩ := hne
    obtain ⟨a, rfl⟩ := hsurj x
    exact ⟨(a, r), hx⟩
  have hpair' : ∀ a ∈ S', ∀ b ∈ S',
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    intro a ha b hb
    obtain ⟨z, hz1, hz2⟩ := hpair _ ha _ hb
    obtain ⟨z0, rfl⟩ := hsurj z
    refine ⟨z0, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← hdist]
      exact hz1
    · rw [Metric.mem_closedBall, ← hdist]
      exact hz2
  obtain ⟨z, hz⟩ := hP S' hne' hpair'
  refine ⟨e z, Set.mem_iInter₂.2 fun b hb => ?_⟩
  obtain ⟨b', hb'⟩ := hsurj b.1
  have hmem : (b', b.2) ∈ S' := by
    show (e b', b.2) ∈ S
    rw [hb']
    exact hb
  have := Set.mem_iInter₂.1 hz _ hmem
  rw [Metric.mem_closedBall] at this ⊢
  rw [← hb', hdist]
  exact this

theorem exists_addMonoidHom_norm_le_eq_norm (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (hP : Desingularization.AbsorbingWords.SphericallyComplete P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (x : Q) :
    ∃ Λ : Q →+ P, (∀ a y, Λ (i a * y) = a * Λ y) ∧ (∀ y, ‖Λ y‖ ≤ ‖y‖) ∧ ‖Λ x‖ = ‖x‖ := by
  classical
  obtain ⟨π, hπc, hπn⟩ := Desingularization.SemistableReduction.AffinoidFrames.existsNormOneRetraction Q i.fieldRange (sphericallyComplete_fieldRange_of_isometry i hi hP)
  obtain ⟨a, ha⟩ := honto ‖x‖ (norm_nonneg _)
  let u : Q := if x = 0 then 1 else i a / x
  have hu : ‖u‖ = 1 := by
    by_cases hx : x = 0
    · simp [u, hx]
    · simp only [u, if_neg hx, norm_div, hi, ha]
      exact div_self (norm_ne_zero_iff.2 hx)
  have pre : ∀ z : i.fieldRange, ∃ b, i b = z := fun z => RingHom.mem_fieldRange.1 z.2
  choose pr hpr using pre
  have hinj : Function.Injective i := i.injective
  let Λ : Q →+ P :=
    { toFun := fun y => pr (π (u * y))
      map_zero' := hinj (by rw [hpr, mul_zero, map_zero, map_zero]; rfl)
      map_add' := fun y y' => hinj (by
        rw [map_add, hpr, hpr, hpr, mul_add, map_add]; rfl) }
  have hΛ : ∀ y, i (Λ y) = π (u * y) := fun y => hpr _
  refine ⟨Λ, fun b y => hinj ?_, fun y => ?_, ?_⟩
  · rw [hΛ (i b * y), i.map_mul, hΛ y]
    have hsm : u * (i b * y) = (⟨i b, b, rfl⟩ : i.fieldRange) • (u * y) := by
      rw [Algebra.smul_def]
      show _ = i b * (u * y)
      ring
    rw [hsm, LinearMap.map_smul]
    rfl
  · rw [← hi, hΛ]
    calc ‖((π (u * y) : i.fieldRange) : Q)‖ ≤ ‖u * y‖ := hπn _
      _ = ‖y‖ := by rw [norm_mul, hu, one_mul]
  · rw [← hi, hΛ]
    by_cases hx : x = 0
    · subst hx
      simp
    · have : u * x = ((⟨i a, a, rfl⟩ : i.fieldRange) : Q) := by
        simp only [u, if_neg hx]
        field_simp
      rw [this, hπc, hi, ha]

end

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {σ : Type}

def mapCoeffs (Λ : Q →+ P) (f : MvPowerSeries σ Q) : MvPowerSeries σ P := fun K => Λ (coeff K f)

lemma coeff_mapCoeffs (Λ : Q →+ P) (f : MvPowerSeries σ Q) (K : σ →₀ ℕ) :
    coeff K (mapCoeffs Λ f) = Λ (coeff K f) := rfl

lemma mapCoeffs_add (Λ : Q →+ P) (f g : MvPowerSeries σ Q) :
    mapCoeffs Λ (f + g) = mapCoeffs Λ f + mapCoeffs Λ g := by
  ext K
  simp [coeff_mapCoeffs]

lemma mapCoeffs_sum (Λ : Q →+ P) {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ Q) :
    mapCoeffs Λ (∑ x ∈ s, f x) = ∑ x ∈ s, mapCoeffs Λ (f x) := by
  ext K
  simp [coeff_mapCoeffs]

lemma mapCoeffs_mul_map (i : P →+* Q) (Λ : Q →+ P) (hΛ : ∀ a y, Λ (i a * y) = a * Λ y)
    (F : MvPowerSeries σ Q) (b : MvPowerSeries σ P) : mapCoeffs Λ (F * map i b) = mapCoeffs Λ F * b := by
  classical
  ext K
  rw [coeff_mapCoeffs, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_map, mul_comm, hΛ, mul_comm, coeff_mapCoeffs]

lemma mapCoeffs_subst {j : ℕ} (i : P →+* Q) (Λ : Q →+ P) (hΛ : ∀ a y, Λ (i a * y) = a * Λ y)
    {w : Fin j → MvPowerSeries (Fin j) P} (hw : ∀ m, constantCoeff (w m) = 0)
    (f : MvPowerSeries (Fin j) Q) :
    mapCoeffs Λ (subst (fun m => map i (w m)) f) = subst w (mapCoeffs Λ f) := by
  have hs := hasSubst_of_constantCoeff_zero hw
  have hw' : ∀ m, constantCoeff (map i (w m)) = 0 := fun m => by
    rw [constantCoeff_map, hw m, map_zero]
  have hs' := hasSubst_of_constantCoeff_zero hw'
  ext K
  rw [coeff_mapCoeffs, coeff_subst hs', AddMonoidHom.map_finsum _ (coeff_subst_finite hs' f K),
    coeff_subst hs]
  refine finsum_congr fun d => ?_
  have hm : (d.prod fun s e => map i (w s) ^ e) = map i (d.prod fun s e => w s ^ e) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [hm, coeff_map, smul_eq_mul, smul_eq_mul, mul_comm, hΛ, coeff_mapCoeffs, mul_comm]

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] {j d : ℕ}

theorem supN_le_supN_sum_subst_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (hP : Desingularization.AbsorbingWords.SphericallyComplete P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) (hbas : ∀ k, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas k))
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    (c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hc : ∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c k)) (k : Fin d) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c k) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ k', subst (fun m => map i (w m)) (c k') * map i (bas k')) := by
  have hw' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i (w m)) ∧ constantCoeff (map i (w m)) = 0 := fun m =>
    ⟨Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions.isIntegral_map i hi (hw m).1, by rw [constantCoeff_map, (hw m).2, map_zero]⟩
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ k', subst (fun m => map i (w m)) (c k') * map i (bas k')) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun k' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw' (hc k'))
      (Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions.isBounded_map i hi ⟨1, hbas k'⟩)
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun J => ?_
  obtain ⟨Λ, hΛ, hΛn, hΛx⟩ := exists_addMonoidHom_norm_le_eq_norm i hi hP honto (coeff J (c k))
  have hLb : ∀ k', Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (mapCoeffs Λ (c k')) := fun k' => by
    obtain ⟨B, hB⟩ := hc k'
    exact ⟨B, fun K => (hΛn _).trans (hB K)⟩
  have key : mapCoeffs Λ (∑ k', subst (fun m => map i (w m)) (c k') * map i (bas k')) =
      ∑ k', subst w (mapCoeffs Λ (c k')) * bas k' := by
    rw [mapCoeffs_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [mapCoeffs_mul_map i Λ hΛ, mapCoeffs_subst i Λ hΛ (fun m => (hw m).2)]
  calc ‖coeff J (c k)‖ = ‖coeff J (mapCoeffs Λ (c k))‖ := hΛx.symm
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (mapCoeffs Λ (c k)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hLb k) J
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ k', subst w (mapCoeffs Λ (c k')) * bas k') := hiso _ hLb k
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (mapCoeffs Λ (∑ k', subst (fun m => map i (w m)) (c k') * map i (bas k'))) := by
        rw [key]
    _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => (hΛn _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hFb K)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.MonomialPowerDecomposition
