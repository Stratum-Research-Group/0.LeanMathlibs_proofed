import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.LeadingTermPreservation
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix

section
variable {m : ℕ} (mo : MonomialOrder (Fin m)) {κ : Type u} [Field κ]

theorem exists_monic_spanning_family_injective_degree : ∀ (k : ℕ) (W : Submodule κ (MvPolynomial (Fin m) κ)), FiniteDimensional κ W →
    Module.finrank κ W = k → ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) κ),
      Submodule.span κ (Set.range G) = W ∧ (∀ s, mo.Monic (G s)) ∧
      Function.Injective fun s => mo.degree (G s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hW hk
  by_cases hbot : W = ⊥
  · exact ⟨0, Fin.elim0, by simp [hbot], fun s => s.elim0, fun s => s.elim0⟩
  classical
  have hne : ∃ f ∈ W, f ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let D : Set mo.syn := {x | ∃ f ∈ W, f ≠ 0 ∧ mo.toSyn (mo.degree f) = x}
  have hD : D.Nonempty := by
    obtain ⟨f, hf, h0⟩ := hne
    exact ⟨mo.toSyn (mo.degree f), by simp only [D, Set.mem_ofPred_eq]; exact ⟨f, hf, h0, rfl⟩⟩
  have := mo.wellFoundedLT_syn
  have hm := WellFounded.min_mem wellFounded_lt D hD
  simp only [D, Set.mem_ofPred_eq] at hm
  obtain ⟨f₀, hf₀W, hf₀, hmin⟩ := hm
  have hle : ∀ f ∈ W, f ≠ 0 → mo.toSyn (mo.degree f₀) ≤ mo.toSyn (mo.degree f) := by
    intro f hf h0
    rw [hmin]
    exact WellFounded.min_le wellFounded_lt
      (show mo.toSyn (mo.degree f) ∈ D by simp only [D, Set.mem_ofPred_eq]; exact ⟨f, hf, h0, rfl⟩)
  set δ := mo.degree f₀ with hδ
  let W' : Submodule κ (MvPolynomial (Fin m) κ) := W ⊓ LinearMap.ker (lcoeff κ δ)
  have memW' : ∀ f, f ∈ W' ↔ f ∈ W ∧ coeff δ f = 0 := fun f => by
    simp only [W', Submodule.mem_inf, LinearMap.mem_ker, lcoeff_apply]
  have hW'lt : W' < W := by
    refine lt_of_le_of_ne inf_le_left (fun h => ?_)
    have : f₀ ∈ W' := h ▸ hf₀W
    exact (mo.coeff_degree_ne_zero_iff.mpr hf₀) ((memW' _).mp this).2
  have : FiniteDimensional κ W' := Submodule.finiteDimensional_of_le inf_le_left
  have hlt := Submodule.finrank_lt_finrank_of_lt hW'lt
  obtain ⟨r, G', hspan, hmon, hinj⟩ := ih _ (hk ▸ hlt) W' inferInstance rfl
  have hG'W' : ∀ s, G' s ∈ W' := fun s => hspan ▸ Submodule.subset_span ⟨s, rfl⟩
  have hG'deg : ∀ s, mo.toSyn δ < mo.toSyn (mo.degree (G' s)) := by
    intro s
    have hm := (memW' _).mp (hG'W' s)
    refine lt_of_le_of_ne (hle _ hm.1 (hmon s).ne_zero) (fun h => ?_)
    have e : mo.degree (G' s) = δ := mo.toSyn.injective h.symm
    have h1 := (hmon s).coeff_degree
    rw [e, hm.2] at h1
    exact zero_ne_one h1
  have hc : (mo.leadingCoeff f₀)⁻¹ ≠ 0 := inv_ne_zero (mo.leadingCoeff_ne_zero_iff.mpr hf₀)
  set f₁ := (mo.leadingCoeff f₀)⁻¹ • f₀ with hf₁
  have hsupp : f₁.support = f₀.support := support_smul_eq hc f₀
  have hdeg1 : mo.degree f₁ = δ := by unfold MonomialOrder.degree; rw [hsupp]; rfl
  have hcoef1 : coeff δ f₁ = 1 := by
    rw [hf₁, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (mo.leadingCoeff_ne_zero_iff.mpr hf₀)
  have hmon1 : mo.Monic f₁ := by
    unfold MonomialOrder.Monic MonomialOrder.leadingCoeff; rw [hdeg1]; exact hcoef1
  have hf₁W : f₁ ∈ W := W.smul_mem _ hf₀W
  refine ⟨r + 1, Fin.cons f₁ G', ?_, ?_, ?_⟩
  · rw [Fin.range_cons, Submodule.span_insert]
    apply le_antisymm
    · refine sup_le ?_ (hspan ▸ inf_le_left)
      rw [Submodule.span_singleton_le_iff_mem]; exact hf₁W
    · intro w hw
      rw [hspan, Submodule.mem_sup]
      refine ⟨coeff δ w • f₁, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, w - coeff δ w • f₁, ?_,
        by abel⟩
      rw [memW']
      refine ⟨W.sub_mem hw (W.smul_mem _ hf₁W), ?_⟩
      rw [AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hcoef1, mul_one, sub_self]
  · intro s
    refine Fin.cases ?_ (fun s => ?_) s
    · simpa using hmon1
    · simpa using hmon s
  · intro s t
    refine Fin.cases (Fin.cases (fun _ => rfl) (fun t h => ?_) t) (fun s => Fin.cases (fun h => ?_)
      (fun t h => ?_) t) s
    · simp only [Fin.cons_zero, Fin.cons_succ, hdeg1] at h
      exact absurd (congrArg mo.toSyn h) (hG'deg t).ne
    · simp only [Fin.cons_zero, Fin.cons_succ, hdeg1] at h
      exact absurd (congrArg mo.toSyn h.symm) (hG'deg s).ne
    · simp only [Fin.cons_succ] at h
      rw [hinj h]

end

section
variable {m : ℕ} {κ R : Type u} [Field κ] [Field R] (φ : κ →+* R)

theorem degree_map_of_injective (mo : MonomialOrder (Fin m)) (f : MvPolynomial (Fin m) κ) :
    mo.degree (map φ f) = mo.degree f := by
  classical
  unfold MonomialOrder.degree; rw [support_map_of_injective _ φ.injective]

theorem map_mem_span_image {A : Set (MvPolynomial (Fin m) κ)} {x : MvPolynomial (Fin m) κ}
    (hx : x ∈ Submodule.span κ A) : map φ x ∈ Submodule.span R (map φ '' A) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

theorem hasMonicTriangularBasisOver_spanMap (mo : MonomialOrder (Fin m)) (O : Subring R) (J : Set (MvPolynomial (Fin m) κ))
    (hJ : BoundedTotalDegree J) (hφ : ∀ x, φ x ∈ O) : HasMonicTriangularBasisOver mo O (spanMap φ J) := by
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span κ J ≤ restrictTotalDegree (Fin m) κ N :=
    Submodule.span_le.mpr fun G hG => (mem_restrictTotalDegree _ _ _).mpr (hN G hG)
  have : FiniteDimensional κ (Submodule.span κ J) := Submodule.finiteDimensional_of_le hle
  obtain ⟨r, G, hspan, hmon, hinj⟩ := exists_monic_spanning_family_injective_degree mo _ _ this rfl
  refine ⟨r, fun s => map φ (G s), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      exact map_mem_span_image φ (hspan ▸ Submodule.subset_span ⟨s, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 := map_mem_span_image φ (A := Set.range G) (hspan.symm ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
  · intro s β; rw [coeff_map]; exact hφ _
  · intro s
    unfold MonomialOrder.Monic MonomialOrder.leadingCoeff
    rw [degree_map_of_injective, coeff_map, (hmon s).coeff_degree, map_one]
  · intro s t h
    apply hinj
    simpa only [degree_map_of_injective] using h

end

end Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix
