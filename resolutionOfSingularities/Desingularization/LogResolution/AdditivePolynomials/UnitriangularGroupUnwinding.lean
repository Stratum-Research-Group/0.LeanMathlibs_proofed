import Desingularization.LogResolution.AdditivePolynomials.UnitriangularIdempotent
import Desingularization.LogResolution.AdditivePolynomials.FormalOneParameterGroupUnwinding
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis Desingularization.PolydiscAutomorphisms.AdditiveSubstitution

theorem notWoundOfUnitriangularGroup_of_invariantAddSubgroup (p : ℕ) [Fact p.Prime] (hU : InvariantUnwindingAddSubgroup.{u} p) : NotWoundOfUnitriangularGroup.{u} p := by
  intro κ _ _ M Γ hΓ hinf
  classical
  have hM : M ≠ 0 := by
    rintro rfl; exact hinf (Set.toFinite _)
  have : NeZero M := ⟨hM⟩
  have : Infinite κ := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hinf (Set.toFinite _)
  obtain ⟨E₀, hE₀Γ, hE₀inf, hE₀c, hE₀p⟩ := exists_infinite_elementary_abelian_subset_generalLinearGroup Γ hΓ p hinf
  obtain ⟨N, E, P, hEadd, hE0, hEinj, hEsurj, hEP⟩ := exists_injective_polynomial_hom_of_commute_unitriangular (p := p)
    ((fun g : GL (Fin M) κ => (g : Matrix (Fin M) (Fin M) κ)) '' E₀)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← Units.val_mul, ← Units.val_mul, hE₀c x hx y hy])
    (by rintro _ ⟨x, hx, rfl⟩; exact hΓ x (hE₀Γ hx))
    (by rintro _ ⟨x, hx, rfl⟩; rw [← Units.val_pow_eq_pow_val, hE₀p x hx, Units.val_one])
  have hEneg : ∀ t (g : GL (Fin M) κ), (g : Matrix (Fin M) (Fin M) κ) = E t →
      ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) = E (-t) := by
    intro t g hg
    have h1 : E (-t) * E t = 1 := by rw [← hEadd, neg_add_cancel, hE0]
    calc ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)
        = (E (-t) * E t) * ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) := by rw [h1, one_mul]
      _ = E (-t) * ((g : Matrix (Fin M) (Fin M) κ) * ((g⁻¹ : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ)) := by
          rw [hg, mul_assoc]
      _ = E (-t) := by rw [Units.mul_inv, mul_one]
  let H : AddSubgroup (Fin N → κ) :=
    { carrier := {t | ∃ g ∈ Γ, (g : Matrix (Fin M) (Fin M) κ) = E t}
      add_mem' := by
        rintro t t' ⟨g, hg, hgt⟩ ⟨g', hg', hgt'⟩
        exact ⟨g * g', Γ.mul_mem hg hg', by rw [Units.val_mul, hgt, hgt', hEadd]⟩
      zero_mem' := ⟨1, Γ.one_mem, by rw [hE0]; rfl⟩
      neg_mem' := by
        rintro t ⟨g, hg, hgt⟩
        exact ⟨g⁻¹, Γ.inv_mem hg, hEneg t g hgt⟩ }
  let gl : (Fin N → κ) → GL (Fin M) κ := fun t =>
    if h : ∃ g ∈ Γ, (g : Matrix (Fin M) (Fin M) κ) = E t then h.choose else 1
  have hgl : ∀ t ∈ H, gl t ∈ Γ ∧ (gl t : Matrix (Fin M) (Fin M) κ) = E t := by
    intro t ht
    have : gl t = (show ∃ g ∈ Γ, (g : Matrix (Fin M) (Fin M) κ) = E t from ht).choose := dif_pos ht
    rw [this]; exact ht.choose_spec
  have hgl_add : ∀ t ∈ H, ∀ t' ∈ H, gl (t + t') = gl t * gl t' := fun t ht t' ht' =>
    Units.ext (by rw [(hgl _ (H.add_mem ht ht')).2, Units.val_mul, (hgl t ht).2, (hgl t' ht').2, hEadd])
  have hgl0 : gl 0 = 1 := Units.ext (by rw [(hgl 0 H.zero_mem).2, hE0]; rfl)
  have hgl_inj : Set.InjOn gl (H : Set (Fin N → κ)) := fun t ht t' ht' h =>
    hEinj (by rw [← (hgl t ht).2, ← (hgl t' ht').2, h])
  have hHinf : (H : Set (Fin N → κ)).Infinite := by
    let φ : GL (Fin M) κ → (Fin N → κ) := fun g =>
      if h : ∃ t, E t = (g : Matrix (Fin M) (Fin M) κ) then h.choose else 0
    have hφ : ∀ g ∈ E₀, E (φ g) = (g : Matrix (Fin M) (Fin M) κ) := by
      intro g hg
      have h := hEsurj _ ⟨g, hg, rfl⟩
      have : φ g = h.choose := dif_pos h
      rw [this]; exact h.choose_spec
    refine Set.infinite_of_injOn_mapsTo (f := φ) (fun g hg g' hg' h => Units.ext ?_) ?_ hE₀inf
    · rw [← hφ g hg, ← hφ g' hg', h]
    · intro g hg; exact ⟨g, hE₀Γ hg, (hφ g hg).symm⟩
  obtain ⟨H₀, hH₀H, hH₀fin, hU'⟩ := hU κ N H hHinf
  refine ⟨(hH₀fin.image gl).toFinset, ?_, ?_⟩
  · intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    obtain ⟨t, ht, rfl⟩ := hg
    exact (hgl t (hH₀H ht)).1
  · intro m σ J s _ hStab hmul hG₀ hker
    have hs1 : s 1 = 1 := eq_one_of_isLowerUnitriangular_of_eq_mul_self _ (hStab 1 Γ.one_mem).1 (by
      have := hmul 1 Γ.one_mem 1 Γ.one_mem; rwa [one_mul] at this)
    have hsmul : ∀ t ∈ H, ∀ t' ∈ H, s (gl (t + t')) = s (gl t) * s (gl t') := fun t ht t' ht' => by
      rw [hgl_add t ht t' ht']; exact hmul _ (hgl t ht).1 _ (hgl t' ht').1
    let G₁ : AddSubgroup (Fin N → κ) :=
      { carrier := {t | t ∈ H ∧ s (gl t) = 1}
        add_mem' := by
          rintro t t' ⟨ht, hs⟩ ⟨ht', hs'⟩
          exact ⟨H.add_mem ht ht', by rw [hsmul t ht t' ht', hs, hs', one_mul]⟩
        zero_mem' := ⟨H.zero_mem, by rw [hgl0]; exact hs1⟩
        neg_mem' := by
          rintro t ⟨ht, hs⟩
          refine ⟨H.neg_mem ht, ?_⟩
          have := hsmul (-t) (H.neg_mem ht) t ht
          rw [neg_add_cancel, hgl0, hs1, hs, mul_one] at this
          exact this.symm }
    have hH₀G₁ : H₀ ≤ G₁ := fun t ht => ⟨hH₀H ht, hG₀ _ (by
      rw [Set.Finite.mem_toFinset]; exact ⟨t, ht, rfl⟩)⟩
    have hG₁H : G₁ ≤ H := fun t ht => ht.1
    have hG₁fin : (G₁ : Set (Fin N → κ)).Finite := by
      refine Set.Finite.of_finite_image (f := gl) (hker.subset ?_) (hgl_inj.mono fun t ht => ht.1)
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(hgl t ht.1).1, ht.2⟩
    obtain ⟨m', χ, -, -, hfac⟩ := hU' G₁ hH₀G₁ hG₁H hG₁fin
    let fP : Fin m → Fin m → MvPolynomial (Fin N) κ := fun a l =>
      bind₁ (fun z : Fin M × Fin M => P z.1 z.2) (σ a l)
    have hfP : ∀ t ∈ H, ∀ a l, eval t (fP a l) = s (gl t) a l := by
      intro t ht a l
      have h := aeval_bind₁ (R := κ) t (fun z : Fin M × Fin M => P z.1 z.2) (σ a l)
      show aeval t (bind₁ (fun z : Fin M × Fin M => P z.1 z.2) (σ a l)) =
        (σ.map (eval fun z => ((gl t : GL (Fin M) κ) : Matrix (Fin M) (Fin M) κ) z.1 z.2)) a l
      have e : (fun i : Fin M × Fin M => aeval t (P i.1 i.2)) = fun z => E t z.1 z.2 :=
        funext fun z => by rw [hEP]; rfl
      rw [h, Matrix.map_apply, (hgl t ht).2, e]; rfl
    have hinv : ∀ a l, ∀ z ∈ H, ∀ e ∈ G₁, eval (z + e) (fP a l) = eval z (fP a l) := by
      intro a l z hz e he
      rw [hfP _ (H.add_mem hz (hG₁H he)), hfP z hz, hsmul z hz e (hG₁H he), he.2, mul_one]
    choose F' hF' using fun a l => (hfac (fP a l) (hinv a l)).exists
    let f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m') κ) := Matrix.of F'
    have hfz : ∀ z ∈ H, f.map (eval fun l => additivePolyEval p (χ l) z) = s (gl z) := by
      intro z hz; ext a l
      simp only [Matrix.map_apply, f, Matrix.of_apply]
      rw [← hF' a l z hz, hfP z hz]
    let D : Set (Fin m' → κ) := {y | ∃ z ∈ H, y = fun l => additivePolyEval p (χ l) z}
    have hD : ∀ Q : MvPolynomial (Fin m') κ, (∀ y ∈ D, eval y Q = 0) → Q = 0 := by
      intro Q hQ
      exact (hfac 0 (fun z _ e _ => by simp)).unique (fun z hz => by rw [map_zero, hQ _ ⟨z, hz, rfl⟩])
        (fun z hz => by simp)
    have hst : MemUnitriangularStabilizer C J f := memUnitriangularStabilizer_C_of_dense J D hD f (by
      rintro y ⟨z, hz, rfl⟩; rw [hfz z hz]; exact hStab _ (hgl z hz).1)
    have h0 : f.map (eval 0) = 1 := by
      have e : (fun l => additivePolyEval p (χ l) (0 : Fin N → κ)) = 0 := funext fun l => additivePolyEval_zero p (χ l)
      have := hfz 0 H.zero_mem
      rw [e, hgl0, hs1] at this
      exact this
    have hne : f ≠ 1 := by
      intro hf1
      apply hHinf
      refine hG₁fin.subset fun z hz => ⟨hz, ?_⟩
      rw [← hfz z hz, hf1]
      ext a l
      by_cases h : a = l <;> simp [Matrix.one_apply, h]
    exact not_isWound_of_memUnitriangularStabilizer_of_infinite J f hst h0 hne

theorem notWoundOfFormalOneParameterGroup_of_invariantUnwinding (p : ℕ) [Fact p.Prime] (hU : InvariantUnwindingFormalCurve.{u} p) : NotWoundOfFormalOneParameterGroup.{u} p :=
  notWoundOfFormalOneParameterGroup_of_invariantUnwindingFormalCurve p hU

end Desingularization.LogResolution.AnalyticFrames
