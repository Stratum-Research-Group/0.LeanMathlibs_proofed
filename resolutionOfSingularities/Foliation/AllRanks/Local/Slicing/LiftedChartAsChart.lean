import Foliation.AllRanks.Local.Slicing.TransportToCompletion

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section Hens

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_residue_constant_of_isHenselizationAtOrigin {κ : IntermediateField k E} {R : Subalgebra k E} {V : Type*} {y : V → R}
    (h : IsHenselizationAtOrigin κ R y) (z : R) : ∃ c : κ, ∃ hc : (c : E) ∈ R, ¬ IsUnit (z - ⟨c, hc⟩) := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := h
  obtain ⟨ψ, ⟨hψc, hψy⟩, -⟩ := hUP κ (fun _ => 0) (fun _ => zero_mem _)
  refine ⟨ψ z, hk _ (ψ z).2, fun hu => ?_⟩
  have h1 := hu.map ψ
  rw [_root_.map_sub, hψc _ (hk _ (ψ z).2)] at h1
  simp at h1

theorem isHenselizationAtOrigin_comp_equiv {κ : IntermediateField k E} {R : Subalgebra k E} {V W : Type*} {y : V → R}
    (h : IsHenselizationAtOrigin κ R y) (e : W ≃ V) : IsHenselizationAtOrigin κ R (y ∘ e) := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := h
  refine ⟨hk, hHL, fun w => hy _, ?_, ?_⟩
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    exact hspan
  · intro B _ _ _ b hb
    obtain ⟨ψ, ⟨h1, h2⟩, hu⟩ := hUP B (b ∘ e.symm) (fun v => hb _)
    refine ⟨ψ, ⟨h1, fun w => by simpa using h2 (e w)⟩, fun ψ' hψ' => hu ψ' ⟨hψ'.1, fun v => ?_⟩⟩
    have := hψ'.2 (e.symm v)
    simpa using this

end Hens

section Setting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

noncomputable def extendedPointAlgHom (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion)
    (hεi : ∀ z, Q.extendedPoint (Q.completionInclusion (Q.sliceCompletionMap z)) = Q.sliceChart.toAmbient z) : SliceCompletionWithVariable Q.sliceChart →ₐ[k] Ω :=
  { Q.extendedPoint with
    commutes' := fun c => by
      have h := hεi (algebraMap k Q.sliceChart.R c)
      rw [completionMap_algebraMap hcmpH c, MvPowerSeries.algebraMap_apply, hincl.2.1,
        ← MvPowerSeries.algebraMap_apply, AlgHom.commutes] at h
      exact h }

theorem extendedPointAlgHom_apply (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion)
    (hεi : ∀ z, Q.extendedPoint (Q.completionInclusion (Q.sliceCompletionMap z)) = Q.sliceChart.toAmbient z) (f : SliceCompletionWithVariable Q.sliceChart) :
    extendedPointAlgHom Q hcmpH hincl hεi f = Q.extendedPoint f := rfl

theorem isFractionImageUnder_of_isFractionImage {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} (hRle : P.chart.R ≤ R'E)
    (hιR : ∀ (z : P.chart.R) (h : (z : E) ∈ R'E), ι ⟨z, h⟩ = Q.βb (Q.completionMap z)) {z : E} {x : Q.ExtendedFractionField}
    (h : Q.IsFractionImage z x) : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι z x := by
  obtain ⟨a, b, hb, rfl, hx⟩ := h
  exact ⟨⟨a, hRle a.2⟩, ⟨b, hRle b.2⟩, hb, rfl, by rw [hιR, hιR]; exact hx⟩

variable {c : ℕ}

def coeffCountOption (je : Fin c → ℕ) : Option (Fin c) → ℕ
  | none => 0
  | some p => je p

def coeffsOption {je : Fin c → ℕ} (e : (p : Fin c) → Fin (je p) → E) : (o : Option (Fin c)) → Fin (coeffCountOption je o) → E
  | none => fun i => Fin.elim0 i
  | some p => e p

noncomputable def centrePolynomialOption {je : Fin c → ℕ} {e : (p : Fin c) → Fin (je p) → E}
    (Pp : (p : Fin c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (o : Option (Fin c)) → Polynomial (Algebra.adjoin k (Set.range (coeffsOption e o)))
  | none => 0
  | some p => Pp p

noncomputable def liftedChart (κ' : IntermediateField k E) (R'E : Subalgebra k E) (tE : Fin Q.sliceChart.d → R'E)
    (yv : Q.LiftedChartVars → R'E) (eps' : R'E →ₐ[k] Ω) (mp : ℕ) (x : Fin Q.sliceChart.r → E) (qx : Fin Q.sliceChart.r → Fin Q.sliceChart.r → ℤ)
    (nexp : Fin D.numBoundary → Fin Q.sliceChart.r → ℤ) (yS aS : Option (Fin Q.sliceChart.c) → E) (rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ)
    (je : Fin Q.sliceChart.c → ℕ) (e : (p : Fin Q.sliceChart.c) → Fin (je p) → E)
    (Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) : RationalChart D where
  κ := κ'
  d := Q.sliceChart.d
  transcendenceBasis j := tE j
  R := R'E
  r := Q.sliceChart.r
  c := Q.sliceChart.c + 1
  monomialParam i := yv (.inl i)
  boundaryParam i := yv (.inr (.inl i))
  u p := yv (.inr (.inr (finSuccEquiv Q.sliceChart.c p)))
  toAmbient := eps'
  chartRootOrder := mp
  x := x
  monomialExponent := qx
  boundaryExponent := nexp
  y p := yS (finSuccEquiv Q.sliceChart.c p)
  center p := aS (finSuccEquiv Q.sliceChart.c p)
  radiusExponent p := rhS (finSuccEquiv Q.sliceChart.c p)
  numCenterParams p := coeffCountOption je (finSuccEquiv Q.sliceChart.c p)
  centerParam p := coeffsOption e (finSuccEquiv Q.sliceChart.c p)
  centerPoly p := centrePolynomialOption Pp (finSuccEquiv Q.sliceChart.c p)

def finVarsEquivLiftedChartVars : Fin Q.sliceChart.r ⊕ Fin D.numBoundary ⊕ Fin (Q.sliceChart.c + 1) ≃ Q.LiftedChartVars :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv Q.sliceChart.c))

theorem liftedChart_vars (κ' : IntermediateField k E) (R'E : Subalgebra k E) (tE : Fin Q.sliceChart.d → R'E)
    (yv : Q.LiftedChartVars → R'E) (eps' : R'E →ₐ[k] Ω) (mp : ℕ) (x : Fin Q.sliceChart.r → E) (qx : Fin Q.sliceChart.r → Fin Q.sliceChart.r → ℤ)
    (nexp : Fin D.numBoundary → Fin Q.sliceChart.r → ℤ) (yS aS : Option (Fin Q.sliceChart.c) → E) (rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ)
    (je : Fin Q.sliceChart.c → ℕ) (e : (p : Fin Q.sliceChart.c) → Fin (je p) → E)
    (Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (liftedChart Q κ' R'E tE yv eps' mp x qx nexp yS aS rhS je e Pp).vars = yv ∘ finVarsEquivLiftedChartVars Q := by
  funext v
  rcases v with i | i | p <;> rfl

end Setting

end

end Foliation.AllRanks.Local.Slicing
