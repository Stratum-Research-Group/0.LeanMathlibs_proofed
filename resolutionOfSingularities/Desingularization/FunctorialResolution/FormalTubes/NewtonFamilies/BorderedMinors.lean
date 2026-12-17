import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Conditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes Matrix

section

variable {S : Type*} [CommRing S]

def borderedMatrix {c : ℕ} (Am : Matrix (Fin c) (Fin c) S) (b r : Fin c → S) (d : S) :
    Matrix (Fin c ⊕ Fin 1) (Fin c ⊕ Fin 1) S :=
  fromBlocks Am (Matrix.of fun i (_ : Fin 1) => b i) (Matrix.of fun (_ : Fin 1) j => r j) (Matrix.of fun _ _ => d)

lemma borderedMatrix_map {S' : Type*} [CommRing S'] (f : S →+* S') {c : ℕ} (Am : Matrix (Fin c) (Fin c) S)
    (b r : Fin c → S) (d : S) :
    (borderedMatrix Am b r d).map f = borderedMatrix (Am.map f) (f ∘ b) (f ∘ r) (f d) := by
  ext (i | i) (j | j) <;> simp [borderedMatrix]

lemma det_fin_one_of (x : S) : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => x).det = x := by
  rw [Matrix.det_unique]; rfl

lemma det_borderedMatrix_of_isRegular {c : ℕ} (Am : Matrix (Fin c) (Fin c) S) (b r : Fin c → S) (d : S)
    (hA : _root_.IsRegular Am.det) : (borderedMatrix Am b r d).det = d * Am.det - r ⬝ᵥ (Am.adjugate *ᵥ b) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have : borderedMatrix Am b r d = Matrix.reindex (Equiv.emptySum (Fin 0) (Fin 1)).symm
        (Equiv.emptySum (Fin 0) (Fin 1)).symm (Matrix.of fun _ _ => d) := by
      ext (i | i) (j | j)
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · simp [borderedMatrix, Equiv.emptySum]
    rw [this, Matrix.det_reindex_self, _root_.Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.det_fin_one_of]
    simp [Matrix.det_fin_zero]
  set δ := Am.det
  let N : Matrix (Fin c ⊕ Fin 1) (Fin c ⊕ Fin 1) S :=
    fromBlocks Am.adjugate (-(Matrix.of fun i (_ : Fin 1) => (Am.adjugate *ᵥ b) i)) 0 (Matrix.of fun _ _ => δ)
  have hprod : borderedMatrix Am b r d * N = fromBlocks (δ • (1 : Matrix (Fin c) (Fin c) S)) 0
      (Matrix.of fun (_ : Fin 1) j => (r ᵥ* Am.adjugate) j)
      (Matrix.of fun _ _ => d * δ - r ⬝ᵥ (Am.adjugate *ᵥ b)) := by
    rw [borderedMatrix, fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_adjugate]; simp [δ]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply,
        Fin.sum_univ_one, mul_neg]
      have h : ∑ j, Am i j * (Am.adjugate *ᵥ b) j = δ * b i := by
        have := congrFun (Matrix.mulVec_mulVec b Am Am.adjugate) i
        rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at this
        exact this
      rw [Finset.sum_neg_distrib, h]; ring
    · ext i j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    · ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
      ring
  have hdetN : N.det = δ ^ c := by
    rw [det_fromBlocks_zero₂₁, Matrix.det_adjugate, _root_.Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.det_fin_one_of]
    simp only [Fintype.card_fin]
    rw [← pow_succ, Nat.sub_add_cancel hc]
  have h2 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hdetN, det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, _root_.Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.det_fin_one_of] at h2
  simp only [Fintype.card_fin, mul_one] at h2
  have hreg : _root_.IsRegular (δ ^ c) := hA.pow c
  refine hreg.right (?_ : (borderedMatrix Am b r d).det * δ ^ c = (d * δ - r ⬝ᵥ (Am.adjugate *ᵥ b)) * δ ^ c)
  rw [h2, mul_comm]

lemma det_borderedMatrix {c : ℕ} (Am : Matrix (Fin c) (Fin c) S) (b r : Fin c → S) (d : S) :
    (borderedMatrix Am b r d).det = d * Am.det - r ⬝ᵥ (Am.adjugate *ᵥ b) := by
  classical
  let f : S[X] →+* S := Polynomial.evalRingHom 0
  let A2 : Matrix (Fin c) (Fin c) S[X] := charmatrix (-Am)
  have hA2 : A2.map f = Am := by
    ext i j
    by_cases h : i = j
    · subst h; simp [A2, f, charmatrix_apply_eq]
    · simp [A2, f, charmatrix_apply_ne _ _ _ h]
  have hC : ∀ v : Fin c → S, f ∘ (Polynomial.C ∘ v) = v := fun v => by funext i; simp [f]
  have key := det_borderedMatrix_of_isRegular A2 (Polynomial.C ∘ b) (Polynomial.C ∘ r) (Polynomial.C d)
    (Matrix.charpoly_monic (-Am)).isRegular
  have h1 := congrArg f key
  rw [RingHom.map_det, RingHom.mapMatrix_apply, borderedMatrix_map, hA2, hC, hC,
    show f (Polynomial.C d) = d by simp [f]] at h1
  have hv : f ∘ (A2.adjugate *ᵥ (Polynomial.C ∘ b)) = Am.adjugate *ᵥ b := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      RingHom.mapMatrix_apply, hA2, hC]
  rw [h1, map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hA2, RingHom.map_dotProduct, hC, hv]
  simp [f]

end

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

def snocEmbedding {c R : ℕ} (J : Fin c ↪ Fin R) (j₀ : Fin R) (hj : j₀ ∉ Set.range J) : Fin (c + 1) ↪ Fin R :=
  ⟨Fin.snoc (α := fun _ => Fin R) J j₀, by
    intro a b h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact (hj ⟨b, h.symm⟩).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact (hj ⟨a, h⟩).elim
      | cast b => simp only [Fin.snoc_castSucc] at h; rw [J.injective h]⟩

@[simp] lemma snocEmbedding_castSucc {c R : ℕ} (J : Fin c ↪ Fin R) (j₀ : Fin R) (hj : j₀ ∉ Set.range J) (a : Fin c) :
    snocEmbedding J j₀ hj a.castSucc = J a := Fin.snoc_castSucc (α := fun _ => Fin R) _ _ _

@[simp] lemma snocEmbedding_last {c R : ℕ} (J : Fin c ↪ Fin R) (j₀ : Fin R) (hj : j₀ ∉ Set.range J) :
    snocEmbedding J j₀ hj (Fin.last c) = j₀ := Fin.snoc_last (α := fun _ => Fin R) _ _

lemma det_borderedMatrix_mem (hK0 : DerivativeMinorMem.{u}) (E : EtaleCoordinateChart F A) (m : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (x : A)
    (hg : ∀ i, g i ∈ E.vanishingIdeal m) (hx : x ∈ E.vanishingIdeal m) (j₀ : Fin E.numCoords) (hj : j₀ ∉ Set.range J) :
    (borderedMatrix (E.jacobianMatrix g J) (fun i => E.derivation j₀ (g i)) (fun j => E.derivation (J j) x) (E.derivation j₀ x)).det ∈ E.vanishingIdeal m := by
  let f : Fin (E.codim + 1) → A := Fin.snoc (α := fun _ => A) g x
  have hf : ∀ a, f a ∈ E.vanishingIdeal m := by
    intro a
    induction a using Fin.lastCases with
    | last => simpa [f] using hx
    | cast a => simpa [f] using hg a
  have h := hK0 k B A F E m f (snocEmbedding J j₀ hj) hf
  have heq : borderedMatrix (E.jacobianMatrix g J) (fun i => E.derivation j₀ (g i)) (fun j => E.derivation (J j) x) (E.derivation j₀ x) =
      Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (Matrix.of fun a b => E.derivation (snocEmbedding J j₀ hj b) (f a)) := by
    have hc1 : ∀ j : Fin E.codim, Fin.castAdd 1 j = Fin.castSucc j := fun _ => rfl
    have hl : Fin.natAdd E.codim (0 : Fin 1) = Fin.last E.codim := Fin.ext rfl
    ext (i | i) (j | j)
    · simp [borderedMatrix, f, EtaleCoordinateChart.jacobianMatrix, hc1]
    · simp [borderedMatrix, f, Fin.fin_one_eq_zero j, hc1, hl]
    · simp [borderedMatrix, f, Fin.fin_one_eq_zero i, hc1, hl]
    · simp [borderedMatrix, f, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, hl]
  rw [heq, Matrix.det_reindex_self]
  exact h

theorem pow_mul_minor_mem_of_derivative_bounds (hK0 : DerivativeMinorMem.{u}) (hK1 : PowMulMemSquareOfDerivatives.{u}) : PowMulMinorMemOfContact.{u} := by
  intro k B A _ _ _ _ _ F h₃ hh₃ E
  obtain ⟨e, he⟩ := hK1 k B A F h₃ hh₃ E
  refine ⟨e, fun m hm g J hg x hx => ?_⟩
  set Am := E.jacobianMatrix g J with hAm
  set δ := E.jacobianDet g J with hδ
  set r : Fin E.codim → A := fun j => E.derivation (J j) x
  set mv : Fin E.codim → A := r ᵥ* Am.adjugate
  set w := δ * x - ∑ i, mv i * g i with hw
  have hgs : ∀ (v : Fin E.codim → A), ∑ i, v i * g i ∈ E.vanishingIdeal m :=
    fun v => Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hg i)
  have hwI : w ∈ E.vanishingIdeal m := Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hx) (hgs mv)
  have hcore : ∀ j₀, δ * E.derivation j₀ x - ∑ i, mv i * E.derivation j₀ (g i) ∈ E.vanishingIdeal m := by
    intro j₀
    have hdot : ∑ i, mv i * E.derivation j₀ (g i) = r ⬝ᵥ (Am.adjugate *ᵥ fun i => E.derivation j₀ (g i)) := by
      rw [Matrix.dotProduct_mulVec]; rfl
    by_cases hj : j₀ ∈ Set.range J
    · obtain ⟨kk, rfl⟩ := hj
      have : ∑ i, mv i * E.derivation (J kk) (g i) = δ * r kk := by
        have h1 : ∑ i, mv i * E.derivation (J kk) (g i) = (mv ᵥ* Am) kk := by
          simp [Matrix.vecMul, dotProduct, hAm, EtaleCoordinateChart.jacobianMatrix]
        rw [h1, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
        rfl
      rw [this]; simp [r]
    · have := det_borderedMatrix_mem hK0 E m g J x hg hx j₀ hj
      rw [det_borderedMatrix] at this
      rw [hdot, mul_comm]; exact this
  have hdw : ∀ j, E.derivation j w ∈ E.vanishingIdeal m := by
    intro j
    have e1 : E.derivation j w = (δ * E.derivation j x - ∑ i, mv i * E.derivation j (g i)) +
        (x * E.derivation j δ - ∑ i, g i * E.derivation j (mv i)) := by
      rw [hw, map_sub, Derivation.leibniz, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
      ring
    rw [e1]
    refine Ideal.add_mem _ (hcore j) (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hx) ?_)
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hg i)
  have hT := he m hm w hwI hdw
  have e2 : E.parameter ^ h₃ * δ * x = E.parameter ^ h₃ * w + ∑ i, (E.parameter ^ h₃ * mv i) * g i := by
    rw [hw, mul_sub, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  rw [e2]
  refine Ideal.add_mem _ ?_ ?_
  · have : E.vanishingIdeal m ^ 2 ⊔ Ideal.span {E.parameter ^ (m - e)} ≤
        Ideal.span (Set.range g) ⊔ E.vanishingIdeal m ^ 2 ⊔ Ideal.span {E.parameter ^ (m - e)} :=
      sup_le_sup_right le_sup_right _
    exact this hT
  · refine Ideal.mem_sup_left (Ideal.mem_sup_left ?_)
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
