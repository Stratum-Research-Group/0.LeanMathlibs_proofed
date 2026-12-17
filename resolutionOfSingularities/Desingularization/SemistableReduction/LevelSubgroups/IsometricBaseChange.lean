import Desingularization.SemistableReduction.LevelSubgroups.PolydiscAutomorphismEvaluation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries

theorem exists_baseChange_of_isometry {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    [NormedField Q] [Algebra k Q] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (S : PowerSeriesModel p ι t j)
    (e : P →ₐ[k] Q) (he : ∀ x, ‖e x‖ = ‖x‖) (ι' : K →ₐ[k] Q) (hι : ∀ g, ι' g = e (ι g)) :
    ∃ S' : PowerSeriesModel p ι' t j, S'.M = S.M ∧
      ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map (e : P →+* Q) (S.Φ h) := by
  classical
  let Φ' : S.M →ₐ[k] MvPowerSeries (Fin n) Q := (MvPowerSeries.mapAlgHom (σ := Fin n) e).comp S.Φ
  have hΦ' : ∀ h, Φ' h = map (e : P →+* Q) (S.Φ h) := fun h => rfl
  refine ⟨PowerSeriesModel.mk S.M S.a S.pow_mem S.base_mem Φ' ?_ ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [hΦ', constantCoeff_map, S.vc.const h]
      simp [hι]
    · intro h I
      rw [hΦ', coeff_map]
      have h1 := S.vc.contr h I
      simp only [AlgHom.comp_apply] at h1 ⊢
      rw [hι]
      simpa [he] using h1
    · intro N m c hc
      obtain ⟨r, h, a, ha, hI⟩ := S.vc.gen N m c hc
      refine ⟨r, h, fun s => e (a s), ?_, ?_⟩
      · intro s
        have := ha s
        simp only [AlgHom.comp_apply] at this ⊢
        rw [hι, he, he]
        exact this
      · intro I hI'
        have key : (∑ s, e (a s) • Φ' (h s)) = map (e : P →+* Q) (∑ s, a s • S.Φ (h s)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hΦ', smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
          rfl
        rw [key, coeff_map, hI I hI', ← map_X (f := (e : P →+* Q)), coeff_map]
  · intro m I hI
    refine S.base m I ?_
    intro h0
    apply hI
    show coeff I (map (e : P →+* Q) (S.Φ ⟨t m.1, S.base_mem m⟩)) = 0
    rw [coeff_map, h0, map_zero]
  · intro h h' hh
    have : h' = h := Subtype.ext hh
    subst this
    rfl

theorem exists_isometricEmbedding_initialField {k : Type u} [Field k] (hBE : UniversalPolydiscs.ExistsBigExtension.{u} k) (hUE : UniversalPolydiscs.IsometryExtends.{u})
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] {p : ℕ}
    {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top) :
    ∃ (E : BigIsometricExtension k P) (i₀' : Y.P₀ →ₐ[k] E.Q), (∀ x, ‖i₀' x‖ = ‖x‖) ∧ ∀ g : K, i₀' (Y.ι₀ g) = E.i (η g) := by
  classical
  have hi₀ : ∀ x, ‖Y.i₀ x‖ = ‖x‖ := by
    intro x
    rw [← Y.ξ_C x, Y.ξ_iso]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C x
  obtain ⟨Q, _, _, _, i, hbig, hiso, hcard⟩ :=
    hBE P (fun c hc => Y.T.big.triv c hc) (max (Cardinal.mk K) Cardinal.aleph0)
  let f : K →ₐ[k] Q := (i.comp Y.i₀).comp Y.ι₀
  let e : K ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  let F : Subfield Q := f.fieldRange.toSubfield
  let σ : F →+* Q := (i.comp η).toRingHom.comp (e.symm : f.fieldRange →+* K)
  have hσf : ∀ g : K, ∀ x : F, (x : Q) = f g → σ x = i (η g) := by
    intro g x hx
    have : e.symm x = g := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext hx
    show i (η (e.symm x)) = i (η g)
    rw [this]
  have hσ : ∀ x : F, ‖σ x‖ = ‖(x : Q)‖ := by
    intro x
    obtain ⟨g, hg⟩ : ∃ g, e g = x := ⟨e.symm x, e.apply_symm_apply x⟩
    have hx : (x : Q) = f g := by rw [← hg]; rfl
    rw [hσf g x hx, hx, hiso]
    show ‖η g‖ = ‖i (Y.i₀ (Y.ι₀ g))‖
    rw [hiso, hi₀, Y.iso₀]
  have hFc : Cardinal.mk F < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) :=
    lt_of_le_of_lt (le_trans (le_of_eq (Cardinal.mk_congr e.toEquiv).symm) (le_max_left _ _)) hcard
  have hac : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := lt_of_le_of_lt (le_max_right _ _) hcard
  obtain ⟨G, hGiso, hG⟩ := hUE Q ⟨hbig.ac, hbig.sph, hbig.onto⟩ F σ hσ (Or.inl ⟨hac, hFc⟩)
  have hGk : ∀ c : k, G (algebraMap k Q c) = algebraMap k Q c := by
    intro c
    have hmem : algebraMap k Q c ∈ F := ⟨algebraMap k K c, by simp [f]⟩
    have := hG ⟨algebraMap k Q c, hmem⟩
    simp only at this
    rw [this, hσf (algebraMap k K c) ⟨_, hmem⟩ (by simp [f])]
    simp
  let Ga : Q ≃ₐ[k] Q := AlgEquiv.ofRingEquiv (f := G) hGk
  refine ⟨⟨Q, hbig, i, hiso⟩, (Ga.toAlgHom.comp (i.comp Y.i₀)), ?_, ?_⟩
  · intro x
    show ‖G (i (Y.i₀ x))‖ = ‖x‖
    rw [hGiso, hiso, hi₀]
  · intro g
    show G (i (Y.i₀ (Y.ι₀ g))) = i (η g)
    have hmem : i (Y.i₀ (Y.ι₀ g)) ∈ F := ⟨g, rfl⟩
    rw [show G (i (Y.i₀ (Y.ι₀ g))) = G ((⟨_, hmem⟩ : F) : Q) from rfl, hG]
    exact hσf g _ rfl

end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
