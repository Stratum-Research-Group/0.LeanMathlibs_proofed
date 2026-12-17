import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.InvariantSeparation
import Desingularization.SemistableReduction.TaylorPolydiscs.InvariantDisplacement
import Desingularization.SemistableReduction.TaylorPolydiscs.MaximumModulusPrinciple
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

lemma exists_gt_forall_le_or_le_of_finite {S : Set ℝ} (hS : S.Finite) (d : ℝ) : ∃ s1, d < s1 ∧ ∀ s ∈ S, s ≤ d ∨ s1 ≤ s := by
  classical
  set F := (hS.subset (Set.inter_subset_left (t := Set.Ioi d))).toFinset with hF
  by_cases hne : F.Nonempty
  · refine ⟨F.min' hne, ?_, fun s hs => ?_⟩
    · exact ((Set.Finite.mem_toFinset _).1 (F.min'_mem hne)).2
    · by_cases hsd : s ≤ d
      · exact Or.inl hsd
      · right
        exact F.min'_le _ ((Set.Finite.mem_toFinset _).2 ⟨hs, lt_of_not_ge hsd⟩)
  · refine ⟨d + 1, by linarith, fun s hs => Or.inl ?_⟩
    by_contra hsd
    exact hne ⟨s, (Set.Finite.mem_toFinset _).2 ⟨hs, lt_of_not_ge hsd⟩⟩

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma isIntegral_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := fun I => by
  rw [map_sub]
  exact (norm_sub_le_max _ _).trans (max_le (hf I) (hg I))

variable [CompleteSpace P]

lemma bddAbove_norm_sub_eval_integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) {x y : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    BddAbove ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, ⟨hf, -⟩, rfl⟩
  have h1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) f (isBounded_of_isIntegral hf)).trans (supNorm_le_one hf)
  have h2 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hy m).le) f (isBounded_of_isIntegral hf)).trans (supNorm_le_one hf)
  exact (norm_sub_le_max _ _).trans (max_le h1 h2)

lemma nonempty_norm_sub_eval_integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x y : Fin j → P) :
    ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ).Nonempty :=
  ⟨_, 0, ⟨fun I => by simp, fun γ _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero γ⟩, rfl⟩

end

lemma automorphismHasInverse : AutomorphismHasInverse.{u} := by
  intro j P _ _ _ τ hτ
  obtain ⟨σ', hσ', h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  exact ⟨σ', isIntegralMapToOpenPolydisc_of_isAutomorphism hσ', funext h1, funext h2⟩

lemma maximumModulusPrinciple {k : Type u} [Field k] : MaximumModulusPrinciple k := by
  intro j P _ _ _ hP f hf c h I
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hP hf (lt_of_lt_of_le hlt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I))
  exact absurd (h a ha) (not_le.2 hca)

theorem constantDisplacementOnQuotient_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) (hinv : AutomorphismHasInverse.{u}) (hMM : MaximumModulusPrinciple k) : ConstantDisplacementOnQuotient k p := by
  intro j P _ _ _ hP β Δ Γ ρ r w σ hρ hΔ hH hΓΔ hΓ hw hinvw hσ hσΓ hnorm
  have : CompleteSpace P := Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hP.ac
  have hMaxi : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨hQ, hIso, -, hBC⟩ := hT j P hMaxi r w hw
  have hne : Nonempty (Fin j) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso
      apply hσΓ
      subst hj
      convert hΓ.one using 1
    · exact ⟨⟨0, hj⟩⟩
  have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) := fun m => (hQ.1 m).1
  have hwb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := fun m => isBounded_of_isIntegral (hwI m)
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.1 m).2
  have hadw : IsIntegralMapToOpenPolydisc w := fun m => ⟨hwI m, by rw [hw0]; simp⟩
  have hsub : ∀ g, subst w g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := fun g => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0 g).symm
  have hptw0 : mapPoint w 0 = 0 := by
    rw [mapPoint_zero]
    funext m
    exact hw0 m
  have hsurj : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ mapPoint w a = z := by
    intro z hz
    obtain ⟨-, -, hcard⟩ := hBC P (RingHom.id P) (fun x => rfl)
    have := hcard ‹IsAlgClosed P› z hz
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    have hne' : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Nonempty := by
      rw [← Set.encard_pos, this]
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    obtain ⟨a, ha, hza⟩ := hne'
    exact ⟨a, ha, funext hza⟩
  have hwinv : ∀ m, ∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (w m) = w m := fun m =>
    (hinvw (w m) (hwb m)).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, by rw [hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]⟩
  have hadσ := isIntegralMapToOpenPolydisc_of_mem hΔ hσ
  have hex : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs t ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = subst w t := fun m =>
    (hinvw _ (isBounded_subst hadσ (hwb m))).1 fun γ hγ => by
      have hadγ := isIntegralMapToOpenPolydisc_of_mem hΔ (hΓΔ hγ)
      obtain ⟨γ', hγ', he⟩ := hnorm γ hγ
      rw [subst_subst hadγ hadσ (hwb m)]
      have : comp γ σ = comp σ γ' := funext he
      rw [this, ← subst_subst hadσ (isIntegralMapToOpenPolydisc_of_mem hΔ (hΓΔ hγ')) (hwb m), hwinv m γ' hγ']
  choose τ hτb hτeq using hex
  have hτeq' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (τ m) := fun m => by rw [hτeq, hsub]
  have hτI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) := fun m => isIntegral_of_supNorm_le_one (hτb m) (by
    rw [← (hIso (τ m) (hτb m)).2, ← hτeq]
    exact (supNorm_subst_le hadσ (hwb m)).trans (supNorm_le_one (hwI m)))
  have hτ0 : ∀ m, constantCoeff (τ m) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ 0) (w m) := fun m => by
    have e := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P)) (hτeq' m)
    rw [eval_subst hadσ memOpenPolydisc_zero (hwb m), eval_subst hadw memOpenPolydisc_zero (hτb m), hptw0,
      eval_zero] at e
    exact e.symm
  have hσ0ρ : ∀ l, ‖mapPoint σ 0 l‖ ≤ ρ := fun l => by
    rw [mapPoint_zero]
    have h1 := ((hΔ.aut σ hσ).2 l)
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBounded_of_isIntegral (hadσ l).1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)) 0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at h2
    exact h2.trans h1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hσ0ρ (Classical.arbitrary _))
  have hτ0ρ : ∀ m, ‖constantCoeff (τ m)‖ ≤ ρ := fun m => by
    have := norm_evalAt_sub_evalAt_le (hwI m) (memOpenPolydisc_mapPoint hadσ memOpenPolydisc_zero) memOpenPolydisc_zero hρ0 (fun l => by simpa using hσ0ρ l)
    rwa [eval_zero, hw0, sub_zero, ← hτ0] at this
  have hadτ : IsIntegralMapToOpenPolydisc τ := fun m => ⟨hτI m, lt_of_le_of_lt (hτ0ρ m) hρ⟩
  have hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ)‖ = 1 := by
    have e : comp σ w = comp w τ := funext hτeq'
    have e2 : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (comp σ w)) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (comp w τ)) := by rw [e]
    rw [jac_comp hadσ hadw, jac_comp hadw hadτ, map_mul, map_mul,
      constantCoeff_subst hadσ (isBdd_jac_of_forall_isBdd hwb),
      constantCoeff_subst hadw (isBdd_jac_of_forall_isBdd fun m => isBounded_of_isIntegral (hτI m))] at e2
    have hw0' : (fun m => constantCoeff (w m)) = 0 := funext hw0
    rw [hw0', eval_zero] at e2
    have hcn := hQ.2.1
    have h1 := norm_evalAt_eq_norm_constantCoeff hcn (a := fun m => constantCoeff (σ m)) (fun m => (hadσ m).2)
    have h2 := (hΔ.aut σ hσ).1.2
    have hA : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ ≠ 0 := norm_ne_zero_iff.2 hcn.1
    have e3 := congrArg norm e2
    rw [norm_mul, norm_mul, h1, h2, mul_one] at e3
    exact mul_right_cancel₀ hA (e3.symm.trans (one_mul _).symm)
  have hτA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ := ⟨fun m => ⟨hτI m, (hadτ m).2⟩, hjac⟩
  have hτ0ne : ∃ m, constantCoeff (τ m) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨f, hfb, hfinv, hfne⟩ := exists_invariant_evalAt_ne_of_not_mem hinv hΔ hΓΔ hΓ hσ hσΓ
    obtain ⟨g, hgb, rfl⟩ := (hinvw f hfb).1 hfinv
    apply hfne
    rw [hsub, eval_subst hadw (memOpenPolydisc_mapPoint hadσ memOpenPolydisc_zero) hgb, eval_subst hadw memOpenPolydisc_zero hgb, hptw0]
    congr 1
    funext m
    show Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ 0) (w m) = 0
    rw [← hτ0]
    exact hall m
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max (fun m => ‖constantCoeff (τ m)‖)
  obtain ⟨m₁, hm₁⟩ := hτ0ne
  have hδpos : 0 < ‖constantCoeff (τ a₀)‖ := lt_of_lt_of_le (norm_pos_iff.2 hm₁) (ha₀ m₁)
  refine ⟨τ, a₀, hτA, hτeq, norm_pos_iff.1 hδpos, hτ0ρ a₀, ?_⟩
  set δ0 := ‖constantCoeff (τ a₀)‖ with hδ0
  set h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => τ m - X m with hh
  have hhI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h m) := fun m => isIntegral_sub (hτI m) (isIntegral_X m)
  have hhc : ∀ m, constantCoeff (h m) = constantCoeff (τ m) := fun m => by simp [hh]
  have hhv : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (h m) = Desingularization.NonarchimedeanAnalysis.evalTsum z (τ m) - z m := fun z hz m => by
    rw [hh]
    simp only
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (isBounded_of_isIntegral (hτI m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  set Sset : Set ℝ := (fun q : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) × (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) => invariantDisplacement q.1 (mapPoint q.2 0) 0) ''
    ({Γ' | Γ' ⊆ Δ} ×ˢ Δ) with hSset
  have hSfin : Sset.Finite := ((hΔ.fin.finite_subsets).prod hΔ.fin).image _
  obtain ⟨s1, hs1, hgap1⟩ := exists_gt_forall_le_or_le_of_finite hSfin δ0
  have hgap : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ t, t < s1 → (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ t) →
      ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ δ0 := by
    intro z hz t ht hb
    obtain ⟨a, ha, rfl⟩ := hsurj z hz
    have hwa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint w a) := memOpenPolydisc_mapPoint hadw ha
    have hσa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint σ a) := memOpenPolydisc_mapPoint hadσ ha
    have ht0 : 0 ≤ t := (norm_nonneg _).trans (hb (Classical.arbitrary _))
    have hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) (w m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) (h m)‖ :=
      fun m => by
        rw [hhv _ hwa, ← eval_subst hadσ ha (hwb m), hτeq', eval_subst hadw ha (hτb m)]
        rfl
    have hle : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) (h m)‖ ≤ invariantDisplacement Γ (mapPoint σ a) a := fun m => by
      rw [← hval]
      exact le_csSup (bddAbove_norm_sub_eval_integralInvariants Γ hσa ha) ⟨w m, ⟨hwI m, hwinv m⟩, rfl⟩
    have hddt : invariantDisplacement Γ (mapPoint σ a) a ≤ t := by
      refine csSup_le (nonempty_norm_sub_eval_integralInvariants Γ _ _) ?_
      rintro _ ⟨f, ⟨hfI, hfinv⟩, rfl⟩
      obtain ⟨g, hgb, rfl⟩ := (hinvw f (isBounded_of_isIntegral hfI)).1 hfinv
      have hgI : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g := isIntegral_of_supNorm_le_one hgb (by rw [← (hIso g hgb).2]; exact supNorm_le_one hfI)
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) (subst w g) - Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w g)‖ ≤ t
      rw [hsub, eval_subst hadw hσa hgb, eval_subst hadw ha hgb]
      have hpt : mapPoint w (mapPoint σ a) = mapPoint τ (mapPoint w a) := by
        rw [← mapPoint_comp hadσ hadw ha, ← mapPoint_comp hadw hadτ ha]
        congr 1
        exact funext hτeq'
      rw [hpt]
      refine norm_evalAt_sub_evalAt_le hgI (memOpenPolydisc_mapPoint hadτ hwa) hwa ht0 fun l => ?_
      have := hb l
      rwa [hhv _ hwa] at this
    have hmem : invariantDisplacement Γ (mapPoint σ a) a ∈ Sset := by
      obtain ⟨Γ0, hΓ0, σ0, hσ0, he⟩ := exists_invariantDisplacement_eq_at_zero hinv hP hΔ hH hΓΔ hσ ha
      exact ⟨(Γ0, σ0), ⟨hΓ0, hσ0⟩, he.symm⟩
    intro m
    rcases hgap1 _ hmem with h' | h'
    · exact (hle m).trans h'
    · linarith
  have hNormCoeffLe := norm_coeff_le_of_evalAt_gap hMM hP hhI (fun m => by rw [hhc]; exact ha₀ m) (norm_nonneg _) hs1 hgap
  intro m
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hNormCoeffLe m)

end Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem constantDisplacementOnQuotient_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) : ConstantDisplacementOnQuotient k p :=
  Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.constantDisplacementOnQuotient_of_towerProperties hT InvariantDisplacement.automorphismHasInverse InvariantDisplacement.maximumModulusPrinciple

end Desingularization.SemistableReduction.UniversalPolydiscs
