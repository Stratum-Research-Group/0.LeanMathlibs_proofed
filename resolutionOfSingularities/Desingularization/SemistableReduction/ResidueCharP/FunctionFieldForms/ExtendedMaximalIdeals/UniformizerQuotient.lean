import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MaximalIdealSpan
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_sub_restrictSubalgebraHom_mem_maximalIdealSpan (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (p : Ideal A) (hp : p.IsPrime) (hch : IsChartDefinedOverForm L A)
    (R : Subalgebra g.vE.integer K) (hR : R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) [IsLocalRing R]
    (hV : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (r : R) :
    ∃ s : L.restrictSubalgebra R, r - L.restrictSubalgebraHom R s ∈ maximalIdealSpan R := by
  have hAR : A ≤ R := fun x hx => by rw [hR]; exact Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hp (hR.le r.2)
  obtain ⟨sa, hsa, na, ca, ta, hca, hta, ea⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra (L.restrictSubalgebra A) (hch.le a.2)
  obtain ⟨sb, hsb, nb, cb, tb, hcb, htb, eb⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra (L.restrictSubalgebra A) (hch.le b.2)
  let aR : R := ⟨a, hAR a.2⟩
  let bR : R := ⟨b, hAR b.2⟩
  let saR : R := ⟨L.incl sa, hAR hsa⟩
  let sbR : R := ⟨L.incl sb, hAR hsb⟩
  have ma : aR - saR ∈ maximalIdealSpan R := mem_maximalIdealSpan_of_eq_sum R Finset.univ ca (fun i _ => hca i) (fun i => L.incl (ta i))
      (fun i _ => hAR (hta i)) _ (by
    show (a : K) - L.incl sa = _
    rw [ea, add_sub_cancel_left])
  have mb : bR - sbR ∈ maximalIdealSpan R := mem_maximalIdealSpan_of_eq_sum R Finset.univ cb (fun i _ => hcb i) (fun i => L.incl (tb i))
      (fun i _ => hAR (htb i)) _ (by
    show (b : K) - L.incl sb = _
    rw [eb, add_sub_cancel_left])
  have hb0 : (b : K) ≠ 0 := fun e0 => hb (by
    have : b = 0 := Subtype.ext e0
    rw [this]; exact p.zero_mem)
  have ub : IsUnit bR :=
    (subalgebra_isUnit_iff R bR).2 ⟨hb0, hR.ge (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))⟩
  have usb : IsUnit sbR := by
    by_contra hn
    have h1 : sbR ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 hn
    have h2 := (IsLocalRing.maximalIdeal R).add_mem (maximalIdealSpan_le_maximalIdeal R hV mb) h1
    rw [sub_add_cancel] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 h2 ub
  have hsb' := (subalgebra_isUnit_iff R sbR).1 usb
  have hs : sa * sb⁻¹ ∈ L.restrictSubalgebra R := by
    show L.incl (sa * sb⁻¹) ∈ R
    rw [map_mul, map_inv₀]
    exact R.mul_mem (hAR hsa) hsb'.2
  refine ⟨⟨sa * sb⁻¹, hs⟩, ?_⟩
  rw [← Ideal.mul_unit_mem_iff_mem (maximalIdealSpan R) (ub.mul usb)]
  have key : (r - L.restrictSubalgebraHom R ⟨sa * sb⁻¹, hs⟩) * (bR * sbR) = (aR - saR) * sbR - saR * (bR - sbR) := by
    apply Subtype.ext
    show ((r : K) - L.incl (sa * sb⁻¹)) * ((b : K) * L.incl sb) =
      ((a : K) - L.incl sa) * L.incl sb - L.incl sa * ((b : K) - L.incl sb)
    rw [map_mul, map_inv₀]
    have h0 : L.incl sb ≠ 0 := hsb'.1
    have h1 : L.incl sa * (L.incl sb)⁻¹ * ((b : K) * L.incl sb) = L.incl sa * b := by field_simp
    linear_combination L.incl sb * e - h1
  rw [key]
  exact (maximalIdealSpan R).sub_mem (Ideal.mul_mem_right _ _ ma) (Ideal.mul_mem_left _ _ mb)

theorem uniformizerForm_mem_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.uniformizerForm ∈ L.restrictSubalgebra R := by
  show L.incl L.uniformizerForm ∈ R
  rw [L.inclusion_uniformizerForm]
  exact R.algebraMap_mem (⟨L.ϖ, L.lt.le⟩ : g.vE.integer)

theorem restrictSubalgebraHom_mem_maximalIdealSpan_iff (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (s : L.restrictSubalgebra R) :
    L.restrictSubalgebraHom R s ∈ maximalIdealSpan R ↔ s ∈ Ideal.span {(⟨L.uniformizerForm, uniformizerForm_mem_restrictSubalgebra L R⟩ : L.restrictSubalgebra R)} := by
  constructor
  · intro h
    have h1 : L.incl s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' (∅ : Set L.FormField) ∪
        {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) := by
      have : ∀ x : R, x ∈ maximalIdealSpan R → (x : K) ∈ Submodule.span R (L.incl '' (∅ : Set L.FormField) ∪
          {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span (Or.inr hx)
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
        | smul a x _ hx => exact Submodule.smul_mem _ a hx
      exact this _ h
    have h2 := (specialFiberMemIffForm kk g K L R hV hP ∅ s (Set.empty_subset _) s.2).1 h1
    have h3 : (s : L.FormField) ∈ Submodule.span (L.restrictSubalgebra R) ({L.uniformizerForm} : Set L.FormField) := by
      have : (∅ : Set L.FormField) ∪ {L.uniformizerForm} = {L.uniformizerForm} := Set.empty_union _
      rw [this] at h2
      exact h2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact Ideal.mem_span_singleton'.2 ⟨a, Subtype.ext ha⟩
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨L.ϖ, L.lt, L.inclusion_uniformizerForm⟩)

theorem nonempty_quotient_uniformizerForm_ringEquiv (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (p : Ideal A) (hp : p.IsPrime) (hch : IsChartDefinedOverForm L A)
    (R : Subalgebra g.vE.integer K) (hR : R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) [IsLocalRing R]
    (hV : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    Nonempty ((L.restrictSubalgebra R ⧸ Ideal.span {(⟨L.uniformizerForm, uniformizerForm_mem_restrictSubalgebra L R⟩ : L.restrictSubalgebra R)}) ≃+* (R ⧸ maximalIdealSpan R)) := by
  have hVt : IsVertical g R := hV g.π g.π_lt
  have hP : IsPointDefinedOverForm L R := by
    have := (formOfVerticalLocalization kk g K L A p hp hch (hR ▸ hVt)).1
    rwa [← hR] at this
  let φ : L.restrictSubalgebra R →+* R ⧸ maximalIdealSpan R := (Ideal.Quotient.mk (maximalIdealSpan R)).comp (L.restrictSubalgebraHom R)
  have hs : Function.Surjective φ := fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨s, h⟩ := exists_sub_restrictSubalgebraHom_mem_maximalIdealSpan L A p hp hch R hR hV r
    exact ⟨s, (Ideal.Quotient.eq.2 h).symm⟩
  have hk : Ideal.span {(⟨L.uniformizerForm, uniformizerForm_mem_restrictSubalgebra L R⟩ : L.restrictSubalgebra R)} = RingHom.ker φ := by
    ext s
    rw [RingHom.mem_ker, ← restrictSubalgebraHom_mem_maximalIdealSpan_iff L R hVt hP s]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hs)⟩

end Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
