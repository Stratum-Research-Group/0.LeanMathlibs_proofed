import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.PresentedAlgebra
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
open MvPolynomial (C X aeval)

section

variable {R : Type u} [CommRing R] (J : JetPresentation R) {Λ : Type u} [CommRing Λ]

noncomputable def basisChangeVariable (g : Matrix (Fin J.rank) (Fin J.rank) Λ) (l : Fin J.rank) : MvPolynomial (Fin J.rank) Λ :=
  ∑ s, C (g s l) * X s

lemma sum_sub_one_mem_span_algebraRelations (σ : R →+* Λ) :
    (∑ l, C (σ (J.unitCoeff l)) * X l - 1 : MvPolynomial (Fin J.rank) Λ) ∈ Ideal.span (J.algebraRelations σ) := by
  exact Ideal.subset_span (Or.inr rfl)

lemma mul_sub_sum_mem_span_algebraRelations (σ : R →+* Λ) {i j : Fin J.rank} (h : J.DegreesInRange i j) :
    (X i * X j - ∑ l, C (σ (J.mulCoeff i j l)) * X l : MvPolynomial (Fin J.rank) Λ) ∈ Ideal.span (J.algebraRelations σ) := by
  exact Ideal.subset_span (Or.inl ⟨i, j, h, rfl⟩)

lemma sum_C_basisChangeVariable (g : Matrix (Fin J.rank) (Fin J.rank) Λ) (v : Fin J.rank → Λ) :
    ∑ l, C (v l) * basisChangeVariable J g l = ∑ s, C (∑ l, g s l * v l) * X s := by
  simp only [basisChangeVariable, Finset.mul_sum, ← mul_assoc, ← map_mul, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (v l)]

lemma basisChangeVariable_mul (g : Matrix (Fin J.rank) (Fin J.rank) Λ) (i j : Fin J.rank) :
    basisChangeVariable J g i * basisChangeVariable J g j = ∑ a, ∑ b, C (g a i * g b j) * (X a * X b) := by
  simp only [basisChangeVariable, Finset.sum_mul_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

def IsBasisChange (σ σ₁ : R →+* Λ) (g : Matrix (Fin J.rank) (Fin J.rank) Λ) : Prop :=
  (∀ s l, g s l ≠ 0 → J.degree s = J.degree l) ∧ (∀ s, ∑ l, g s l * σ (J.unitCoeff l) = σ₁ (J.unitCoeff s)) ∧
  (∀ i j, J.DegreesInRange i j → ∀ s, ∑ l, g s l * σ (J.mulCoeff i j l) = ∑ a, ∑ b, g a i * g b j * σ₁ (J.mulCoeff a b s))

lemma aeval_basisChangeVariable_mem {σ σ₁ : R →+* Λ} {g : Matrix (Fin J.rank) (Fin J.rank) Λ} (hg : IsBasisChange J σ σ₁ g) :
    ∀ z ∈ J.algebraRelations σ, aeval (basisChangeVariable J g) z ∈ Ideal.span (J.algebraRelations σ₁) := by
  intro z hz
  rcases hz with ⟨i, j, hij, rfl⟩ | rfl
  · have key : aeval (basisChangeVariable J g)
          (X i * X j - ∑ l, C (σ (J.mulCoeff i j l)) * X l : MvPolynomial (Fin J.rank) Λ) =
        ∑ a, ∑ b, C (g a i * g b j) * (X a * X b - ∑ s, C (σ₁ (J.mulCoeff a b s)) * X s) := by
      rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, basisChangeVariable_mul]
      simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      rw [sum_C_basisChangeVariable J g (fun l => σ (J.mulCoeff i j l))]
      simp only [hg.2.2 i j hij, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      simp only [map_sum, Finset.sum_mul, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [key]
    refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
    by_cases h0 : g a i = 0 ∨ g b j = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    · rw [not_or] at h0
      have hab : J.DegreesInRange a b := by
        unfold JetPresentation.DegreesInRange at hij ⊢
        rw [hg.1 a i h0.1, hg.1 b j h0.2]
        exact hij
      exact Ideal.mul_mem_left _ _ (mul_sub_sum_mem_span_algebraRelations J σ₁ hab)
  · have key : aeval (basisChangeVariable J g)
          (∑ l, C (σ (J.unitCoeff l)) * X l - 1 : MvPolynomial (Fin J.rank) Λ) =
        ∑ s, C (σ₁ (J.unitCoeff s)) * X s - 1 := by
      rw [map_sub, map_one, map_sum]
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      rw [sum_C_basisChangeVariable J g (fun l => σ (J.unitCoeff l))]
      simp only [hg.2.1]
    rw [key]
    exact sum_sub_one_mem_span_algebraRelations J σ₁

noncomputable def basisChangeHom {σ σ₁ : R →+* Λ} {g : Matrix (Fin J.rank) (Fin J.rank) Λ} (hg : IsBasisChange J σ σ₁ g) :
    J.PresentedAlgebra σ →ₐ[Λ] J.PresentedAlgebra σ₁ :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ Λ _).comp (aeval (basisChangeVariable J g))) (fun a ha => by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.span_le.mpr (fun z hz => aeval_basisChangeVariable_mem J hg z hz) :
      Ideal.span (J.algebraRelations σ) ≤ Ideal.comap (aeval (basisChangeVariable J g)) (Ideal.span (J.algebraRelations σ₁))) ha)

lemma basisChangeHom_mk {σ σ₁ : R →+* Λ} {g : Matrix (Fin J.rank) (Fin J.rank) Λ} (hg : IsBasisChange J σ σ₁ g)
    (p : MvPolynomial (Fin J.rank) Λ) :
    basisChangeHom J hg (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (aeval (basisChangeVariable J g) p) := by
  rfl

lemma basisChangeHom_comp {σ σ₁ : R →+* Λ} {g h : Matrix (Fin J.rank) (Fin J.rank) Λ} (hg : IsBasisChange J σ σ₁ g)
    (hh : IsBasisChange J σ₁ σ h) (hhg : h * g = 1) :
    (basisChangeHom J hh).comp (basisChangeHom J hg) = AlgHom.id Λ (J.PresentedAlgebra σ) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
  rw [basisChangeHom_mk, basisChangeHom_mk, MvPolynomial.aeval_X]
  congr 1
  show aeval (basisChangeVariable J h) (∑ s, C (g s i) * X s) = X i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
  rw [sum_C_basisChangeVariable J h (fun s => g s i)]
  have hgi : ∀ t, ∑ s, h t s * g s i = (1 : Matrix (Fin J.rank) (Fin J.rank) Λ) t i := by
    intro t
    rw [← hhg, Matrix.mul_apply]
  simp only [hgi, Matrix.one_apply, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)}
  {w : Fin J.rank → K}

lemma jetValue_mul {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : Fin J.rank → Λ)
    (hm : ∀ i j, J.DegreesInRange i j → lam i * lam j = ∑ l, σ (J.mulCoeff i j l) * lam l) {ν ν' : ℕ × ℕ}
    (hlow : (ν + ν').1 + (ν + ν').2 ≤ J.degreeBound) (Dx Dy : Fin J.rank → powerSubalgebra k Q.baseIdeal q) :
    jetValue J σ (ν + ν')
      (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then Dx i * Dy j * J.mulCoeff i j l else 0) lam =
      jetValue J σ ν Dx lam * jetValue J σ ν' Dy lam := by
  have hdeg : ∀ i j, J.degree i = ν ∧ J.degree j = ν' → J.DegreesInRange i j := by
    rintro i j ⟨hi, hj⟩
    unfold JetPresentation.DegreesInRange
    rw [hi, hj]
    exact hlow
  have lhs : ∀ l, (if J.degree l = ν + ν' then
        σ (∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then Dx i * Dy j * J.mulCoeff i j l else 0) * lam l
      else 0) = ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then
        σ (Dx i) * σ (Dy j) * (σ (J.mulCoeff i j l) * lam l) else 0 := by
    intro l
    by_cases hl : J.degree l = ν + ν'
    · rw [if_pos hl, RingHom.map_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RingHom.map_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hP : J.degree i = ν ∧ J.degree j = ν'
      · rw [if_pos hP, if_pos hP, map_mul, map_mul]
        ring
      · rw [if_neg hP, if_neg hP, map_zero, zero_mul]
    · rw [if_neg hl]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hP : J.degree i = ν ∧ J.degree j = ν'
      · have h0 : J.mulCoeff i j l = 0 := by
          by_contra hne
          exact hl (by rw [J.mulCoeff_degree i j l hne, hP.1, hP.2])
        rw [if_pos hP, h0, map_zero, zero_mul, mul_zero]
      · rw [if_neg hP]
  unfold jetValue
  simp only [lhs]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hP : J.degree i = ν ∧ J.degree j = ν'
  · simp only [if_pos hP]
    rw [if_pos hP.1, if_pos hP.2, ← Finset.mul_sum, ← hm i j (hdeg i j hP)]
    ring
  · simp only [if_neg hP, Finset.sum_const_zero]
    rcases not_and_or.mp hP with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

lemma pieceHom_one (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : Fin J.rank → Λ) (hu : ∑ l, σ (J.unitCoeff l) * lam l = 1) : jetGradedHom hJ σ lam 0 ⟨1, Q.one_mem_piece⟩ = 1 := by
  have h0 : (0 : ℕ × ℕ).1 + (0 : ℕ × ℕ).2 ≤ J.degreeBound := by simp
  show jetGradedValue hJ σ lam 0 ⟨1, Q.one_mem_piece⟩ = 1
  rw [jetGradedValue_eq hJ σ lam h0 Q.one_mem_piece (jetRepresents_one hJ), jetValue_unit, hu]

lemma pieceHom_mul (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : Fin J.rank → Λ) (hm : ∀ i j, J.DegreesInRange i j → lam i * lam j = ∑ l, σ (J.mulCoeff i j l) * lam l)
    (ν ν' : ℕ × ℕ) (x : Q.piece ν) (y : Q.piece ν')
    (hlow : (ν + ν').1 + (ν + ν').2 ≤ J.degreeBound) :
    jetGradedHom hJ σ lam (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y x.2 y.2⟩ =
      jetGradedHom hJ σ lam ν x * jetGradedHom hJ σ lam ν' y := by
  have hlow' := hlow
  simp only [Prod.fst_add, Prod.snd_add] at hlow'
  have hν : ν.1 + ν.2 ≤ J.degreeBound := by omega
  have hν' : ν'.1 + ν'.2 ≤ J.degreeBound := by omega
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have rx := jetRepresents_jetCoefficients hJ hν hx
  have ry := jetRepresents_jetCoefficients hJ hν' hy
  change jetGradedValue hJ σ lam (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y hx hy⟩ =
    jetGradedValue hJ σ lam ν ⟨x, hx⟩ * jetGradedValue hJ σ lam ν' ⟨y, hy⟩
  rw [jetGradedValue_eq hJ σ lam hlow _ (jetRepresents_mul hJ hlow hy rx ry), jetGradedValue_eq hJ σ lam hν hx rx,
    jetGradedValue_eq hJ σ lam hν' hy ry]
  exact jetValue_mul σ lam hm hlow _ _

noncomputable def reesToPoint (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : Fin J.rank → Λ) (hu : ∑ l, σ (J.unitCoeff l) * lam l = 1)
    (hm : ∀ i j, J.DegreesInRange i j → lam i * lam j = ∑ l, σ (J.mulCoeff i j l) * lam l) : Q.bigradedAlgebra →+* Λ :=
  (hpres.2 Λ (jetGradedHom hJ σ lam) (pieceHom_one hJ σ lam hu) (pieceHom_mul hJ σ lam hm)).exists.choose

lemma reesToPoint_generator (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : Fin J.rank → Λ) (hu : ∑ l, σ (J.unitCoeff l) * lam l = 1)
    (hm : ∀ i j, J.DegreesInRange i j → lam i * lam j = ∑ l, σ (J.mulCoeff i j l) * lam l)
    {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (hD : JetRepresents κ J w ν x D) :
    reesToPoint hJ hpres σ lam hu hm (Q.generator hx) = jetValue J σ ν D lam := by
  unfold reesToPoint
  rw [(hpres.2 Λ (jetGradedHom hJ σ lam) (pieceHom_one hJ σ lam hu) (pieceHom_mul hJ σ lam hm)).exists.choose_spec ν ⟨x, hx⟩ hν]
  exact jetGradedValue_eq hJ σ lam hν hx hD

lemma reesToPoint_of_mem_pow (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : Fin J.rank → Λ) (hu : ∑ l, σ (J.unitCoeff l) * lam l = 1)
    (hm : ∀ i j, J.DegreesInRange i j → lam i * lam j = ∑ l, σ (J.mulCoeff i j l) * lam l) :
    ∀ a ∈ Q.baseIdeal ^ m, reesToPoint hJ hpres σ lam hu hm (algebraMap A Q.bigradedAlgebra a) = 0 := by
  intro a ha
  have h1 : a • (1 : K) ∈ Q.piece 0 := Submodule.smul_mem _ a Q.one_mem_piece
  have hD : JetRepresents κ J w 0 (a • (1 : K)) 0 := by
    refine jetRepresents_of_lift (jetGenerator_mem hJ) (fun _ => 0) (fun i _ => by simp) ?_
    rw [jetCombination_zero, sub_zero]
    exact Submodule.smul_mem_smul ha Q.one_mem_piece
  rw [algebraMap_eq_bigradedGenerator Q a, reesToPoint_generator hJ hpres σ lam hu hm (by simp) h1 hD]
  unfold jetValue
  simp

lemma reesToPoint_lift (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : Fin J.rank → Λ) (hu : ∑ l, σ (J.unitCoeff l) * lam l = 1)
    (hm : ∀ i j, J.DegreesInRange i j → lam i * lam j = ∑ l, σ (J.mulCoeff i j l) * lam l) (c : powerSubalgebra k Q.baseIdeal q) :
    reesToPoint hJ hpres σ lam hu hm (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c := by
  change reesToPoint hJ hpres σ lam hu hm (algebraMap A Q.bigradedAlgebra (jetCoeffLift κ c)) = σ c
  have h1 : jetCoeffLift κ c • (1 : K) ∈ Q.piece 0 := Submodule.smul_mem _ _ Q.one_mem_piece
  have hD : JetRepresents κ J w 0 (jetCoeffLift κ c • (1 : K)) (fun l => c * J.unitCoeff l) := by
    refine jetRepresents_of_lift (jetGenerator_mem hJ) (fun l => jetCoeffLift κ c * jetCoeffLift κ (J.unitCoeff l))
      (fun i _ => by simp only [map_mul, quotient_mk_jetCoeffLift]) ?_
    rw [jetCombination_smul, ← smul_sub]
    have h := jetRepresents_one hJ
    unfold JetRepresents at h
    exact Submodule.smul_mem _ _ h
  rw [algebraMap_eq_bigradedGenerator Q _, reesToPoint_generator hJ hpres σ lam hu hm (by simp) h1 hD]
  have hval : jetValue J σ 0 (fun l => c * J.unitCoeff l) lam = σ c * jetValue J σ 0 J.unitCoeff lam := by
    unfold jetValue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [map_mul, mul_assoc]
    · rw [mul_zero]
  rw [hval, jetValue_unit, hu, mul_one]

lemma toTruncatedReesAlgebra_eq_mk (c : powerSubalgebra k Q.baseIdeal q) :
    Q.toTruncatedReesAlgebra κ c = Ideal.Quotient.mk _ (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) := by
  simp only [BigradedData.toTruncatedReesAlgebra, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  conv_lhs => rw [← quotient_mk_jetCoeffLift κ c]
  rfl

lemma mk_algebraMap_of_mem_pow : ∀ a ∈ Q.baseIdeal ^ m,
    (Ideal.Quotient.mk (Ideal.map (algebraMap A Q.bigradedAlgebra) (Q.baseIdeal ^ m))) (algebraMap A Q.bigradedAlgebra a) = 0 := by
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)

lemma truncated_mul_relation (hJ : Q.IsJetBasis q m κ J w) (i j : Fin J.rank) (hij : J.DegreesInRange i j) :
    (Ideal.Quotient.mk _ (Q.generator (jetGenerator_mem hJ i)) : Q.TruncatedReesAlgebra m) * Ideal.Quotient.mk _ (Q.generator (jetGenerator_mem hJ j)) =
      ∑ l, Q.toTruncatedReesAlgebra κ (J.mulCoeff i j l) * Ideal.Quotient.mk _ (Q.generator (jetGenerator_mem hJ l)) := by
  have key := eval_bigradedGenerator_of_jetRepresents hJ (Q.toTruncatedReesAlgebra κ)
    (Ideal.Quotient.mk (Ideal.map (algebraMap A Q.bigradedAlgebra) (Q.baseIdeal ^ m)))
    mk_algebraMap_of_mem_pow (fun c => (toTruncatedReesAlgebra_eq_mk c).symm)
    (Q.mul_mem_piece _ _ _ _ (jetGenerator_mem hJ i) (jetGenerator_mem hJ j)) (jetRepresents_generator_mul hJ i j hij)
  rw [← map_mul, bigradedGenerator_mul, key, jetValue_structureConstant]

lemma truncated_unit_relation (hJ : Q.IsJetBasis q m κ J w) :
    ∑ l, Q.toTruncatedReesAlgebra κ (J.unitCoeff l) * (Ideal.Quotient.mk _ (Q.generator (jetGenerator_mem hJ l)) : Q.TruncatedReesAlgebra m) = 1 := by
  have key := eval_bigradedGenerator_of_jetRepresents hJ (Q.toTruncatedReesAlgebra κ)
    (Ideal.Quotient.mk (Ideal.map (algebraMap A Q.bigradedAlgebra) (Q.baseIdeal ^ m)))
    mk_algebraMap_of_mem_pow (fun c => (toTruncatedReesAlgebra_eq_mk c).symm) Q.one_mem_piece (jetRepresents_one hJ)
  rw [jetValue_unit, bigradedGenerator_one, map_one] at key
  exact key.symm

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)}
  {w : Fin J.rank → K}
  {Λ : Type u} [CommRing Λ] [Algebra (powerSubalgebra k Q.baseIdeal q) Λ] [Algebra (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m)]

noncomputable local instance (priority := high) truncatedModuleStructure : Module (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) := Algebra.toModule

local instance isScalarTower_presented : IsScalarTower (powerSubalgebra k Q.baseIdeal q) Λ (J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

lemma tensor_algebraMap_mul_includeRight (x : powerSubalgebra k Q.baseIdeal q) (y : Q.TruncatedReesAlgebra m) :
    algebraMap Λ (TensorProduct (powerSubalgebra k Q.baseIdeal q) Λ (Q.TruncatedReesAlgebra m)) (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ x) *
      (Algebra.TensorProduct.includeRight (R := powerSubalgebra k Q.baseIdeal q) (A := Λ) (B := Q.TruncatedReesAlgebra m)) y =
      (Algebra.TensorProduct.includeRight (R := powerSubalgebra k Q.baseIdeal q) (A := Λ) (B := Q.TruncatedReesAlgebra m))
        (algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) x * y) := by
  have h : (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ x) ⊗ₜ[powerSubalgebra k Q.baseIdeal q] (1 : Q.TruncatedReesAlgebra m) =
      (1 : Λ) ⊗ₜ (algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) x) :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul x
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, h, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

noncomputable def polynomialToTensor (hJ : Q.IsJetBasis q m κ J w) :
    MvPolynomial (Fin J.rank) Λ →ₐ[Λ] TensorProduct (powerSubalgebra k Q.baseIdeal q) Λ (Q.TruncatedReesAlgebra m) :=
  aeval (fun i => (Algebra.TensorProduct.includeRight (R := powerSubalgebra k Q.baseIdeal q) (A := Λ) (B := Q.TruncatedReesAlgebra m))
    (Ideal.Quotient.mk _ (Q.generator (jetGenerator_mem hJ i))))

lemma polynomialToTensor_relation (hJ : Q.IsJetBasis q m κ J w) (hS : algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) = Q.toTruncatedReesAlgebra κ) :
    ∀ z ∈ J.algebraRelations (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ), polynomialToTensor (Λ := Λ) hJ z = 0 := by
  have hinc : ∀ (c : powerSubalgebra k Q.baseIdeal q) (y : Q.TruncatedReesAlgebra m),
      algebraMap Λ (TensorProduct (powerSubalgebra k Q.baseIdeal q) Λ (Q.TruncatedReesAlgebra m)) (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ c) *
        (Algebra.TensorProduct.includeRight (R := powerSubalgebra k Q.baseIdeal q) (A := Λ) (B := Q.TruncatedReesAlgebra m)) y =
      (Algebra.TensorProduct.includeRight (R := powerSubalgebra k Q.baseIdeal q) (A := Λ) (B := Q.TruncatedReesAlgebra m))
        (Q.toTruncatedReesAlgebra κ c * y) := by
    intro c y
    rw [tensor_algebraMap_mul_includeRight, hS]
  intro z hz
  unfold polynomialToTensor
  rcases hz with ⟨i, j, hij, rfl⟩ | rfl
  · rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_sum]
    simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hinc]
    simp only [← map_mul, ← map_sum, ← map_sub]
    rw [map_mul (Ideal.Quotient.mk (Ideal.map (algebraMap A Q.bigradedAlgebra) (Q.baseIdeal ^ m))),
      truncated_mul_relation hJ i j hij, sub_self, map_zero]
  · rw [map_sub, map_one, map_sum]
    simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hinc]
    simp only [← map_mul, ← map_sum]
    rw [truncated_unit_relation hJ, map_one, sub_self]

noncomputable def presentedToTensor (hJ : Q.IsJetBasis q m κ J w) (hS : algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) = Q.toTruncatedReesAlgebra κ) :
    J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ) →ₐ[Λ] TensorProduct (powerSubalgebra k Q.baseIdeal q) Λ (Q.TruncatedReesAlgebra m) :=
  Ideal.Quotient.liftₐ _ (polynomialToTensor hJ) (fun _ ha =>
    (Ideal.span_le.mpr (fun z hz => polynomialToTensor_relation hJ hS z hz) :
      Ideal.span (J.algebraRelations (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ)) ≤ RingHom.ker (polynomialToTensor (Λ := Λ) hJ)) ha)

lemma presented_algebraMap_eq (x : powerSubalgebra k Q.baseIdeal q) :
    algebraMap (powerSubalgebra k Q.baseIdeal q) (J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ)) x =
      Ideal.Quotient.mk _ (C (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ x)) := rfl

lemma presented_unit_relation : ∑ l, algebraMap (powerSubalgebra k Q.baseIdeal q) (J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ)) (J.unitCoeff l) *
    Ideal.Quotient.mk _ (X l) = 1 := by
  simp only [presented_algebraMap_eq, ← map_mul, ← map_sum]
  exact (Ideal.Quotient.eq.mpr (sum_sub_one_mem_span_algebraRelations J _)).trans (map_one _)

lemma presented_mul_relation : ∀ i j, J.DegreesInRange i j →
    (Ideal.Quotient.mk (Ideal.span (J.algebraRelations (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ))) (X i)) *
      Ideal.Quotient.mk _ (X j) =
    ∑ l, algebraMap (powerSubalgebra k Q.baseIdeal q) (J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ)) (J.mulCoeff i j l) *
      Ideal.Quotient.mk _ (X l) := by
  intro i j hij
  simp only [presented_algebraMap_eq, ← map_mul, ← map_sum]
  exact Ideal.Quotient.eq.mpr (mul_sub_sum_mem_span_algebraRelations J _ hij)

noncomputable def reesToPresented (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) :
    Q.bigradedAlgebra →+* J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ) :=
  reesToPoint hJ hpres (algebraMap (powerSubalgebra k Q.baseIdeal q) (J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ)))
    (fun i => Ideal.Quotient.mk _ (X i)) presented_unit_relation presented_mul_relation

noncomputable def truncatedToPresented (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) :
    Q.TruncatedReesAlgebra m →+* J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ) :=
  Ideal.Quotient.lift _ (reesToPresented hJ hpres) (fun a ha =>
    (Ideal.map_le_of_le_comap (fun b hb => by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact reesToPoint_of_mem_pow hJ hpres _ _ presented_unit_relation presented_mul_relation b hb) :
      Ideal.map (algebraMap A Q.bigradedAlgebra) (Q.baseIdeal ^ m) ≤ RingHom.ker (reesToPresented (Λ := Λ) hJ hpres)) ha)

noncomputable def truncatedToPresentedAlgHom (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound)
    (hS : algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) = Q.toTruncatedReesAlgebra κ) :
    Q.TruncatedReesAlgebra m →ₐ[powerSubalgebra k Q.baseIdeal q] J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ) :=
  AlgHom.mk (truncatedToPresented hJ hpres) (fun x => by
    show truncatedToPresented hJ hpres (algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) x) = _
    rw [hS, toTruncatedReesAlgebra_eq_mk]
    exact reesToPoint_lift hJ hpres _ _ presented_unit_relation presented_mul_relation x)

noncomputable def tensorToPresented (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound)
    (hS : algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) = Q.toTruncatedReesAlgebra κ) :
    TensorProduct (powerSubalgebra k Q.baseIdeal q) Λ (Q.TruncatedReesAlgebra m) →ₐ[Λ] J.PresentedAlgebra (algebraMap (powerSubalgebra k Q.baseIdeal q) Λ) :=
  Algebra.TensorProduct.lift (Algebra.ofId Λ _) (truncatedToPresentedAlgHom hJ hpres hS) (fun _ _ => Commute.all _ _)

lemma tensorToPresented_tmul (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound)
    (hS : algebraMap (powerSubalgebra k Q.baseIdeal q) (Q.TruncatedReesAlgebra m) = Q.toTruncatedReesAlgebra κ) (a : Λ) (b : Q.TruncatedReesAlgebra m) :
    tensorToPresented hJ hpres hS (a ⊗ₜ b) = algebraMap Λ _ a * truncatedToPresentedAlgHom hJ hpres hS b := rfl

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
