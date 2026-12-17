import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SeparatingLinearForms
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DoubleDifference
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.MaximumModulusRescaling
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

lemma exists_gap {S : Set ℝ} (hS : S.Finite) (d : ℝ) : ∃ s1, d < s1 ∧ ∀ s ∈ S, s ≤ d ∨ s1 ≤ s := by
  classical
  set F := (hS.subset (Set.inter_subset_left (t := Set.Ioi d))).toFinset with hF
  by_cases hne : F.Nonempty
  · refine ⟨F.min' hne, ?_, fun s hs => ?_⟩
    · exact ((Set.Finite.mem_toFinset _).1 (F.min'_mem hne)).2
    · by_cases hsd : s ≤ d
      · exact Or.inl hsd
      · right; exact F.min'_le _ ((Set.Finite.mem_toFinset _).2 ⟨hs, lt_of_not_ge hsd⟩)
  · refine ⟨d + 1, by linarith, fun s hs => Or.inl ?_⟩
    by_contra hsd; exact hne ⟨s, (Set.Finite.mem_toFinset _).2 ⟨hs, lt_of_not_ge hsd⟩⟩

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma not_subset (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma isIntegral_sub {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f - g) := fun I => by
  rw [map_sub]
  exact (not_subset _ _).trans (max_le (hf I) (hg I))

variable [CompleteSpace P]

lemma bddAbove_displacements (Γ : Set (Fin j → series j P)) {x y : Fin j → P} (hx : IsInDomain x) (hy : IsInDomain y) :
    BddAbove ((fun f => ‖evalAt x f - evalAt y f‖) '' InvariantSet Γ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, ⟨hf, -⟩, rfl⟩
  have h1 := (norm_eval_le (fun m => (hx m).le) f (isBounded_of_isIntegral hf)).trans (supNorm_le_one hf)
  have h2 := (norm_eval_le (fun m => (hy m).le) f (isBounded_of_isIntegral hf)).trans (supNorm_le_one hf)
  exact (not_subset _ _).trans (max_le h1 h2)

lemma displacements_nonempty (Γ : Set (Fin j → series j P)) (x y : Fin j → P) :
    ((fun f => ‖evalAt x f - evalAt y f‖) '' InvariantSet Γ).Nonempty :=
  ⟨_, 0, ⟨fun I => by simp, fun γ _ => comp_zero γ⟩, rfl⟩

end

lemma automorphism_invariant : IsAutomorphismInvariant.{u} := by
  intro j P _ _ _ τ hτ
  obtain ⟨σ', hσ', h1, h2⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAutomorphism_inv hτ
  exact ⟨σ', admissible_of_isAutomorphism hσ', funext h1, funext h2⟩

lemma max_modulus {k : Type u} [Field k] : MaximumModulus k := by
  intro j P _ _ _ hP f hf c h I
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := exists_point_gt_of_large hP hf (lt_of_lt_of_le hlt (norm_coeff_le_supNorm hf I))
  exact absurd (h a ha) (not_le.2 hca)

theorem constant_displacement_of_invariant {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : towerOfExtensions.{u} p) (hinv : IsAutomorphismInvariant.{u}) (hMM : MaximumModulus k) : constantDisplacement k p := by
  intro j P _ _ _ hP β Δ Γ ρ r w σ hρ hΔ hH hΓΔ hΓ hw hinvw hσ hσΓ hnorm
  have : CompleteSpace P := isComplete_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hP.ac
  have hMaxi : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨hQ, hIso, -, hBC⟩ := hT j P hMaxi r w hw
  have hne : Nonempty (Fin j) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso; apply hσΓ; subst hj
      convert hΓ.one using 1
    · exact ⟨⟨0, hj⟩⟩
  have hwI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) := fun m => (hQ.1 m).1
  have hwb : ∀ m, IsBounded (w m) := fun m => isBounded_of_isIntegral (hwI m)
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.1 m).2
  have hadw : IsAdmissible w := fun m => ⟨hwI m, by rw [hw0]; simp⟩
  have hsub : ∀ g, subst w g = comparison w g := fun g => (comp_eq_subst hw0 g).symm
  have hptw0 : point w 0 = 0 := by rw [point_zero]; funext m; exact hw0 m
  have hsurj : ∀ z, IsInDomain z → ∃ a, IsInDomain a ∧ point w a = z := by
    intro z hz
    obtain ⟨-, -, hcard⟩ := hBC P (RingHom.id P) (fun x => rfl)
    have := hcard ‹IsAlgClosed P› z hz
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    have hne' : {a | IsInDomain a ∧ ∀ m, evalAt a (w m) = z m}.Nonempty := by
      rw [← Set.encard_pos, this]
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    obtain ⟨a, ha, hza⟩ := hne'
    exact ⟨a, ha, funext hza⟩
  have hwinv : ∀ m, ∀ γ ∈ Γ, comparison γ (w m) = w m := fun m =>
    (hinvw (w m) (hwb m)).2 ⟨X m, hasBoundedCoeffs_X m, by rw [hsub, comp_X]⟩
  have hadσ := admissible_of_mem hΔ hσ
  have hex : ∀ m, ∃ t : series j P, IsBounded t ∧ comparison σ (w m) = subst w t := fun m =>
    (hinvw _ (isBounded_comp hadσ (hwb m))).1 fun γ hγ => by
      have hadγ := admissible_of_mem hΔ (hΓΔ hγ)
      obtain ⟨γ', hγ', he⟩ := hnorm γ hγ
      rw [comp_comp hadγ hadσ (hwb m)]
      have : comp γ σ = comp σ γ' := funext he
      rw [this, ← comp_comp hadσ (admissible_of_mem hΔ (hΓΔ hγ')) (hwb m), hwinv m γ' hγ']
  choose τ hτb hτeq using hex
  have hτeq' : ∀ m, comparison σ (w m) = comparison w (τ m) := fun m => by rw [hτeq, hsub]
  have hτI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m) := fun m => isIntegral_of_supNorm_le (hτb m) (by
    rw [← (hIso (τ m) (hτb m)).2, ← hτeq]
    exact (supNorm_comp_le hadσ (hwb m)).trans (supNorm_le_one (hwI m)))
  have hτ0 : ∀ m, constantCoeff (τ m) = evalAt (point σ 0) (w m) := fun m => by
    have e := congrArg (evalAt (0 : Fin j → P)) (hτeq' m)
    rw [eval_comp hadσ zero_mem_disk (hwb m), eval_comp hadw zero_mem_disk (hτb m), hptw0,
      eval_zero_point] at e
    exact e.symm
  have hσ0ρ : ∀ l, ‖point σ 0 l‖ ≤ ρ := fun l => by
    rw [point_zero]
    have h1 := ((hΔ.aut σ hσ).2 l)
    have h2 := norm_coeff_le_supNorm (hasBoundedCoeffs_sub (isBounded_of_isIntegral (hadσ l).1) (hasBoundedCoeffs_X l)) 0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_X,
      sub_zero] at h2
    exact h2.trans h1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hσ0ρ (Classical.arbitrary _))
  have hτ0ρ : ∀ m, ‖constantCoeff (τ m)‖ ≤ ρ := fun m => by
    have := lipschitzWith (hwI m) (mem_disk_point hadσ zero_mem_disk) zero_mem_disk hρ0 (fun l => by simpa using hσ0ρ l)
    rwa [eval_zero_point, hw0, sub_zero, ← hτ0] at this
  have hadτ : IsAdmissible τ := fun m => ⟨hτI m, lt_of_le_of_lt (hτ0ρ m) hρ⟩
  have hjac : ‖constantCoeff (jacobian τ)‖ = 1 := by
    have e : comp σ w = comp w τ := funext hτeq'
    have e2 : constantCoeff (jacobian (comp σ w)) = constantCoeff (jacobian (comp w τ)) := by rw [e]
    rw [jacobian_comp hadσ hadw, jacobian_comp hadw hadτ, map_mul, map_mul,
      constantCoeff_comp hadσ (isBounded_jacobian hwb), constantCoeff_comp hadw (isBounded_jacobian fun m => isBounded_of_isIntegral (hτI m))] at e2
    have hw0' : (fun m => constantCoeff (w m)) = 0 := funext hw0
    rw [hw0', eval_zero_point] at e2
    have hcn := hQ.2.1
    have h1 := norm_eval_const hcn (a := fun m => constantCoeff (σ m)) (fun m => (hadσ m).2)
    have h2 := (hΔ.aut σ hσ).1.2
    have hA : ‖constantCoeff (jacobian w)‖ ≠ 0 := norm_ne_zero_iff.2 hcn.1
    have e3 := congrArg norm e2
    rw [norm_mul, norm_mul, h1, h2, mul_one] at e3
    have := mul_right_cancel₀ hA (e3.symm.trans (one_mul _).symm)
    exact this
  have hτA : IsAutomorphism τ := ⟨fun m => ⟨hτI m, (hadτ m).2⟩, hjac⟩
  have hτ0ne : ∃ m, constantCoeff (τ m) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨f, hfb, hfinv, hfne⟩ := separating hinv hΔ hΓΔ hΓ hσ hσΓ
    obtain ⟨g, hgb, rfl⟩ := (hinvw f hfb).1 hfinv
    apply hfne
    rw [hsub, eval_comp hadw (mem_disk_point hadσ zero_mem_disk) hgb, eval_comp hadw zero_mem_disk hgb, hptw0]
    congr 1; funext m
    show evalAt (point σ 0) (w m) = 0
    rw [← hτ0]; exact hall m
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max (fun m => ‖constantCoeff (τ m)‖)
  obtain ⟨m₁, hm₁⟩ := hτ0ne
  have hδpos : 0 < ‖constantCoeff (τ a₀)‖ := lt_of_lt_of_le (norm_pos_iff.2 hm₁) (ha₀ m₁)
  refine ⟨τ, a₀, hτA, hτeq, norm_pos_iff.1 hδpos, hτ0ρ a₀, ?_⟩
  set δ0 := ‖constantCoeff (τ a₀)‖ with hδ0
  set h : Fin j → series j P := fun m => τ m - X m with hh
  have hhI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (h m) := fun m => isIntegral_sub (hτI m) (isIntegral_X m)
  have hhc : ∀ m, constantCoeff (h m) = constantCoeff (τ m) := fun m => by simp [hh]
  have hhv : ∀ z, IsInDomain z → ∀ m, evalAt z (h m) = evalAt z (τ m) - z m := fun z hz m => by
    rw [hh]; simp only
    rw [eval_sub hz (isBounded_of_isIntegral (hτI m)) (hasBoundedCoeffs_X m), eval_X]
  set Sset : Set ℝ := (fun q : Set (Fin j → series j P) × (Fin j → series j P) => doubleDifference q.1 (point q.2 0) 0) ''
    ({Γ' | Γ' ⊆ Δ} ×ˢ Δ) with hSset
  have hSfin : Sset.Finite := ((hΔ.fin.finite_subsets).prod hΔ.fin).image _
  obtain ⟨s1, hs1, hgap1⟩ := exists_gap hSfin δ0
  have hgap : ∀ z, IsInDomain z → ∀ t, t < s1 → (∀ m, ‖evalAt z (h m)‖ ≤ t) → ∀ m, ‖evalAt z (h m)‖ ≤ δ0 := by
    intro z hz t ht hb
    obtain ⟨a, ha, rfl⟩ := hsurj z hz
    have hwa : IsInDomain (point w a) := mem_disk_point hadw ha
    have hσa : IsInDomain (point σ a) := mem_disk_point hadσ ha
    have ht0 : 0 ≤ t := (norm_nonneg _).trans (hb (Classical.arbitrary _))
    have hval : ∀ m, ‖evalAt (point σ a) (w m) - evalAt a (w m)‖ = ‖evalAt (point w a) (h m)‖ := fun m => by
      rw [hhv _ hwa, ← eval_comp hadσ ha (hwb m), hτeq', eval_comp hadw ha (hτb m)]; rfl
    have hle : ∀ m, ‖evalAt (point w a) (h m)‖ ≤ doubleDifference Γ (point σ a) a := fun m => by
      rw [← hval]
      exact le_csSup (bddAbove_displacements Γ hσa ha) ⟨w m, ⟨hwI m, hwinv m⟩, rfl⟩
    have hddt : doubleDifference Γ (point σ a) a ≤ t := by
      refine csSup_le (displacements_nonempty Γ _ _) ?_
      rintro _ ⟨f, ⟨hfI, hfinv⟩, rfl⟩
      obtain ⟨g, hgb, rfl⟩ := (hinvw f (isBounded_of_isIntegral hfI)).1 hfinv
      have hgI : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g := isIntegral_of_supNorm_le hgb (by rw [← (hIso g hgb).2]; exact supNorm_le_one hfI)
      show ‖evalAt (point σ a) (subst w g) - evalAt a (subst w g)‖ ≤ t
      rw [hsub, eval_comp hadw hσa hgb, eval_comp hadw ha hgb]
      have hpt : point w (point σ a) = point τ (point w a) := by
        rw [← point_comp hadσ hadw ha, ← point_comp hadw hadτ ha]
        congr 1; exact funext hτeq'
      rw [hpt]
      refine lipschitzWith hgI (mem_disk_point hadτ hwa) hwa ht0 fun l => ?_
      have := hb l
      rwa [hhv _ hwa] at this
    have hmem : doubleDifference Γ (point σ a) a ∈ Sset := by
      obtain ⟨Γ0, hΓ0, σ0, hσ0, he⟩ := transport hinv hP hΔ hH hΓΔ hσ ha
      exact ⟨(Γ0, σ0), ⟨hΓ0, hσ0⟩, he.symm⟩
    intro m
    rcases hgap1 _ hmem with h' | h'
    · exact (hle m).trans h'
    · linarith
  have hDisplacementLe := displacement_le hMM hP hhI (fun m => by rw [hhc]; exact ha₀ m) (norm_nonneg _) hs1 hgap
  intro m
  exact supNorm_le (norm_nonneg _) (hDisplacementLe m)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem constant_displacement {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : towerOfExtensions.{u} p) : constantDisplacement k p :=
  ConstantDisplacement.constant_displacement_of_invariant hT ConstantDisplacement.automorphism_invariant ConstantDisplacement.max_modulus

end Desingularization.SemistableReduction.RegularModels.HullDynamics
