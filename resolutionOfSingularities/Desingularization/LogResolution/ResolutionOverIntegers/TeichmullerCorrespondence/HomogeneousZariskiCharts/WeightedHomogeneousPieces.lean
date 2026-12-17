import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltFrame
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ}

theorem algebraMap_mem_piece_zero (G : TorusGrading Λ K n) (c : Λ) : algebraMap Λ K c ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one

theorem sum_mem_iSup_piece_ne (G : TorusGrading Λ K n) {ι : Type*} (s : Finset ι) (c : ι → K) (f : ι → Fin n → ℤ)
    (j : Fin n → ℤ) (hc : ∀ i ∈ s, c i ∈ G.pc (f i)) (hf : ∀ i ∈ s, f i ≠ j) :
    ∑ i ∈ s, c i ∈ ⨆ (j' : Fin n → ℤ) (_ : j' ≠ j), G.pc j' := by
  refine Submodule.sum_mem _ fun i hi => ?_
  exact Submodule.mem_iSup_of_mem (f i) (Submodule.mem_iSup_of_mem (hf i hi) (hc i hi))

theorem eq_zero_of_mem_piece_of_mem_iSup_ne (G : TorusGrading Λ K n) {y : K} {j : Fin n → ℤ} (h1 : y ∈ G.pc j)
    (h2 : y ∈ ⨆ (j' : Fin n → ℤ) (_ : j' ≠ j), G.pc j') : y = 0 := by
  have hd := G.indep j
  rw [Submodule.disjoint_def] at hd
  exact hd y h1 h2

variable {σ : Type*}

theorem mem_piece_of_isWeightedHomogeneous (G : TorusGrading Λ K n) {A : Subalgebra Λ K} (ψ : MvPolynomial σ Λ →ₐ[Λ] A) (w : σ → Fin n → ℤ)
    (hw : ∀ v, ((ψ (X v) : A) : K) ∈ G.pc (w v)) {P : MvPolynomial σ Λ} {e : Fin n → ℤ}
    (hP : IsWeightedHomogeneous w P e) : ((ψ P : A) : K) ∈ G.pc e := by
  classical
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simpa using Submodule.add_mem _ hp hq
  | monomial d r hr =>
    subst hr
    have hC : ψ (C r) = algebraMap Λ A r := by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [monomial_eq, map_mul, Subalgebra.coe_mul, hC, map_finsuppProd]
    have h0 : ((algebraMap Λ A r : A) : K) = algebraMap Λ K r := rfl
    rw [h0]
    have : ((d.prod fun v k => ψ (X v) ^ k : A) : K) ∈ G.pc (Finsupp.weight w d) := by
      rw [Finsupp.prod, SubmonoidClass.coe_finsetProd, Finsupp.weight_apply, Finsupp.sum]
      refine HomogeneousGenerators.prod_mem_piece G _ _ _ fun v _ => ?_
      rw [SubmonoidClass.coe_pow]
      exact HomogeneousGenerators.pow_mem_piece G (hw v) _
    simpa using G.mul _ _ _ _ (algebraMap_mem_piece_zero G r) this

theorem exists_eq_weightedHomogeneousComponent_add_sum (w : σ → Fin n → ℤ) (P : MvPolynomial σ Λ) (m : Fin n → ℤ) :
    ∃ s : Finset (Fin n → ℤ), m ∉ s ∧
      P = weightedHomogeneousComponent w m P + ∑ k ∈ s, weightedHomogeneousComponent w k P := by
  classical
  set S := P.support.image (Finsupp.weight w)
  refine ⟨(insert m S).erase m, Finset.notMem_erase _ _, ?_⟩
  rw [Finset.add_sum_erase _ (fun k => weightedHomogeneousComponent w k P) (Finset.mem_insert_self _ _)]
  conv_lhs => rw [← sum_weightedHomogeneousComponent w P]
  rw [finsum_eq_sum_of_support_subset]
  intro k hk
  simp only [Function.mem_support] at hk
  refine Finset.mem_coe.2 (Finset.mem_insert_of_mem ?_)
  by_contra hks
  exact hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hw =>
    hks (Finset.mem_image.2 ⟨d, hd, hw⟩))

theorem exists_isWeightedHomogeneous_preimage (G : TorusGrading Λ K n) {A : Subalgebra Λ K} (ψ : MvPolynomial σ Λ →ₐ[Λ] A)
    (hs : Function.Surjective ψ) (w : σ → Fin n → ℤ) (hw : ∀ v, ((ψ (X v) : A) : K) ∈ G.pc (w v))
    {x : A} {l : Fin n → ℤ} (hx : (x : K) ∈ G.pc l) :
    ∃ P, IsWeightedHomogeneous w P l ∧ ψ P = x := by
  obtain ⟨P, rfl⟩ := hs x
  refine ⟨weightedHomogeneousComponent w l P, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  obtain ⟨s, hls, hP⟩ := exists_eq_weightedHomogeneousComponent_add_sum w P l
  have h0 : ((ψ P : A) : K) = ψ (weightedHomogeneousComponent w l P) +
      ∑ k ∈ s, ((ψ (weightedHomogeneousComponent w k P) : A) : K) := by
    conv_lhs => rw [hP]
    simp
  have h1 : ((ψ P : A) : K) - ψ (weightedHomogeneousComponent w l P) =
      ∑ k ∈ s, ((ψ (weightedHomogeneousComponent w k P) : A) : K) := by
    rw [h0]; ring
  have hz := eq_zero_of_mem_piece_of_mem_iSup_ne G (Submodule.sub_mem _ hx
    (mem_piece_of_isWeightedHomogeneous G ψ w hw (weightedHomogeneousComponent_isWeightedHomogeneous _ _)))
    (h1 ▸ sum_mem_iSup_piece_ne G s _ id l
      (fun k _ => mem_piece_of_isWeightedHomogeneous G ψ w hw (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
      (fun k hk h => hls (h ▸ hk)))
  exact (Subtype.ext (sub_eq_zero.1 hz)).symm

theorem exists_homogeneous_num_den_of_eq_div (G : TorusGrading Λ K n) {A : Subalgebra Λ K} (ψ : MvPolynomial σ Λ →ₐ[Λ] A)
    (hs : Function.Surjective ψ) (w : σ → Fin n → ℤ) (hw : ∀ v, ((ψ (X v) : A) : K) ∈ G.pc (w v))
    {x : K} {l : Fin n → ℤ} (hx : x ∈ G.pc l) {a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hxab : x = a / b) :
    ∃ (a' b' : A) (e : Fin n → ℤ), (a' : K) ∈ G.pc (l + e) ∧ (b' : K) ∈ G.pc e ∧ (b' : K) ≠ 0 ∧
      x * b' = a' := by
  classical
  obtain ⟨B, hB⟩ := hs ⟨b, hb⟩
  obtain ⟨Ac, hA⟩ := hs ⟨a, ha⟩
  have hBv : ((ψ B : A) : K) = b := by rw [hB]
  have hAv : ((ψ Ac : A) : K) = a := by rw [hA]
  have gi := fun k (Q : MvPolynomial σ Λ) => mem_piece_of_isWeightedHomogeneous G ψ w hw
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) k Q)
  obtain ⟨m, hm⟩ : ∃ m, ((ψ (weightedHomogeneousComponent w m B) : A) : K) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, -, hs'⟩ := exists_eq_weightedHomogeneousComponent_add_sum w B 0
    apply hb0
    rw [← hBv, hs']
    simp [hcon]
  obtain ⟨s, hms, hBd⟩ := exists_eq_weightedHomogeneousComponent_add_sum w B m
  obtain ⟨t, ht, hAd⟩ := exists_eq_weightedHomogeneousComponent_add_sum w Ac (l + m)
  have h_b : b = ψ (weightedHomogeneousComponent w m B) +
      ∑ k ∈ s, ((ψ (weightedHomogeneousComponent w k B) : A) : K) := by
    rw [← hBv]; conv_lhs => rw [hBd]
    simp
  have h_a : a = ψ (weightedHomogeneousComponent w (l + m) Ac) +
      ∑ k ∈ t, ((ψ (weightedHomogeneousComponent w k Ac) : A) : K) := by
    rw [← hAv]; conv_lhs => rw [hAd]
    simp
  have hxb : x * b = a := by rw [hxab]; field_simp
  have hz : x * ψ (weightedHomogeneousComponent w m B) - ψ (weightedHomogeneousComponent w (l + m) Ac) =
      ∑ k ∈ t, ((ψ (weightedHomogeneousComponent w k Ac) : A) : K) -
        ∑ k ∈ s, x * ((ψ (weightedHomogeneousComponent w k B) : A) : K) := by
    rw [← Finset.mul_sum]
    linear_combination hxb - x * h_b + h_a
  have h0 := eq_zero_of_mem_piece_of_mem_iSup_ne G
    (Submodule.sub_mem _ (G.mul _ _ _ _ hx (gi m B)) (gi (l + m) Ac))
    (hz ▸ Submodule.sub_mem _
      (sum_mem_iSup_piece_ne G t _ id (l + m) (fun k _ => gi k Ac) (fun k hk h => ht (h ▸ hk)))
      (sum_mem_iSup_piece_ne G s _ (fun k => l + k) (l + m) (fun k _ => G.mul _ _ _ _ hx (gi k B))
        (fun k hk h => hms ((add_left_cancel h) ▸ hk))))
  exact ⟨_, _, m, gi (l + m) Ac, gi m B, hm, sub_eq_zero.1 h0⟩
end

theorem isWeightedHomogeneous_rename {σ τ M : Type*} [AddCommMonoid M] {R : Type*} [CommSemiring R] (f : σ → τ) (w : τ → M)
    {P : MvPolynomial σ R} {e : M} (h : IsWeightedHomogeneous (w ∘ f) P e) :
    IsWeightedHomogeneous w (rename f P) e := by
  classical
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isWeightedHomogeneous_zero R w e
  | add p q _ _ hp hq => simpa using hp.add hq
  | monomial d r hr =>
    rw [rename_monomial]
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [← hr, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
