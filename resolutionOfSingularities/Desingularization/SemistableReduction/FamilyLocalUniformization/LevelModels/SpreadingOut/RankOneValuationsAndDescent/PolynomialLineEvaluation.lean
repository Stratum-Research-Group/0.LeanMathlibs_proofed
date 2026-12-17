import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoordinateEvaluation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem mem_range_of_isIntegralElem_of_etale {P B F : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing B] [Field F] (h : P →+* B)
    (hh : h.Etale) (χ : B →+* F) (hinj : Function.Injective (χ.comp h)) (hgen : ∀ x : F, ∃ a b : B, χ b ≠ 0 ∧ x = χ a / χ b)
    (x : F) (hx : χ.IsIntegralElem x) : x ∈ Set.range χ := by
  letI := h.toAlgebra
  letI := (χ.comp h).toAlgebra
  have hE : Algebra.Etale P B := hh
  let χ' : B →ₐ[P] F := { χ with commutes' := fun _ => rfl }
  have hx' : IsIntegral χ'.range x := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map χ'.rangeRestrict.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨b, hb⟩ := Desingularization.SemistableReduction.LevelSubrings.mem_algHom_range_of_isIntegral_of_etale χ' hinj hgen x hx'
  exact ⟨b, hb⟩

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F] {c d : ℕ}

def consCoordinate (x : F) (Ws : Fin d → F) : Fin (d + 1) → F := Fin.cons x Ws

noncomputable def polynomialLineEval (x : F) (ys : Fin c → F) (Ws : Fin d → F) : MvPolynomial (Fin c ⊕ Fin d) (Polynomial kk) →+* F :=
  MvPolynomial.eval₂Hom (Polynomial.aeval x : Polynomial kk →ₐ[kk] F).toRingHom (Sum.elim ys Ws)

def coordinateReindex : Fin c ⊕ Fin (d + 1) → Option (Fin c ⊕ Fin d) :=
  Sum.elim (fun i => some (Sum.inl i)) (Fin.cases none fun k => some (Sum.inr k))

theorem coordinateReindex_injective : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex : Fin c ⊕ Fin (d + 1) → Option (Fin c ⊕ Fin d)) := by
  rintro (a | a) (b | b) h
  · simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] using h
  · induction b using Fin.cases with
    | zero => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] at h
    | succ b => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] at h
  · induction a using Fin.cases with
    | zero => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] at h
    | succ a => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] at h
  · induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] at h
    | succ a =>
      induction b using Fin.cases with
      | zero => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] at h
      | succ b => simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex] using h

theorem algebraicIndependent_of_polynomialLineEval_injective (x : F) (ys : Fin c → F) (Ws : Fin d → F) (hinj : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws)) :
    AlgebraicIndependent kk (Sum.elim ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws)) := by
  have h1 : AlgebraicIndependent kk (fun o : Option (Fin c ⊕ Fin d) => o.elim x (Sum.elim ys Ws)) := by
    have heq : ((MvPolynomial.aeval (fun o : Option (Fin c ⊕ Fin d) => o.elim x (Sum.elim ys Ws)) :
        MvPolynomial (Option (Fin c ⊕ Fin d)) kk →ₐ[kk] F) : MvPolynomial (Option (Fin c ⊕ Fin d)) kk →+* F) =
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws).comp (MvPolynomial.optionEquivRight kk (Fin c ⊕ Fin d)).toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval, MvPolynomial.optionEquivRight_C]
      · intro o
        cases o with
        | none => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval, MvPolynomial.optionEquivRight_X_none]
        | some j => simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval, MvPolynomial.optionEquivRight_X_some]
    show Function.Injective _
    have h2 : Function.Injective ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws).comp
        (MvPolynomial.optionEquivRight kk (Fin c ⊕ Fin d)).toRingEquiv.toRingHom) :=
      hinj.comp (MvPolynomial.optionEquivRight kk (Fin c ⊕ Fin d)).injective
    rw [← heq] at h2
    exact h2
  have h3 := h1.comp Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateReindex_injective
  convert h3 using 1
  funext j
  rcases j with i | k
  · rfl
  · induction k using Fin.cases with
    | zero => rfl
    | succ k => rfl

theorem monomialsLinearIndependent_of_algebraicIndependent (e0 : Fin 0 → Fˣ) (y : Fin c → F) (W : Fin d → F) (h : AlgebraicIndependent kk (Sum.elim y W)) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := kk) e0 ⊤ y W := by
  have h1 : LinearIndependent kk (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim y W i ^ n) := by
    have h2 := (MvPolynomial.basisMonomials (Fin c ⊕ Fin d) kk).linearIndependent.map'
      (MvPolynomial.aeval (Sum.elim y W) : MvPolynomial (Fin c ⊕ Fin d) kk →ₐ[kk] F).toLinearMap (LinearMap.ker_eq_bot.2 h)
    have he : (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim y W i ^ n) =
        (⇑(MvPolynomial.aeval (Sum.elim y W) : MvPolynomial (Fin c ⊕ Fin d) kk →ₐ[kk] F).toLinearMap ∘
          ⇑(MvPolynomial.basisMonomials (Fin c ⊕ Fin d) kk)) := by
      funext μ
      simp [MvPolynomial.aeval_monomial]
    rw [he]
    exact h2
  have hsnd : Function.Injective (Prod.snd : (⊤ : AddSubmonoid (Fin 0 → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ) → _) := by
    intro a b hab
    exact Prod.ext (Subtype.ext (funext fun i => i.elim0)) hab
  have h3 := h1.comp _ hsnd
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent
  have he : (fun t : (⊤ : AddSubmonoid (Fin 0 → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e0 (t.1 : Fin 0 → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n) =
      ((fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim y W i ^ n) ∘ Prod.snd) := by
    funext t
    simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  rw [he]
  exact h3

theorem mem_range_polynomialLineEval_iff (e0 : Fin 0 → Fˣ) (x : F) (ys : Fin c → F) (Ws : Fin d → F) (z : F) :
    z ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws) ↔ z ∈ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) e0 ⊤ ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws) := by
  constructor
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws (MvPolynomial.C a) = Polynomial.aeval x a := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval]
      rw [h1]
      have h2 : Algebra.adjoin kk {x} ≤ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) e0 ⊤ ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Or.inr ⟨0, rfl⟩))
      exact h2 (Polynomial.aeval_mem_adjoin_singleton kk x)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws (MvPolynomial.X j) = Sum.elim ys Ws j := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval]
      rw [h1]
      refine Algebra.subset_adjoin ?_
      cases j with
      | inl i => exact Or.inl (Or.inr ⟨i, rfl⟩)
      | inr i => exact Or.inr ⟨i.succ, rfl⟩
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with (⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩
      · exact ⟨1, by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]⟩
      · exact ⟨MvPolynomial.X (Sum.inl i), by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval]⟩
      · induction k using Fin.cases with
        | zero => exact ⟨MvPolynomial.C Polynomial.X, by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate]⟩
        | succ k => exact ⟨MvPolynomial.X (Sum.inr k), by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate]⟩
    | algebraMap r => exact ⟨MvPolynomial.C (Polynomial.C r), by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval]⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p * q, by rw [map_mul, hp, hq]⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
