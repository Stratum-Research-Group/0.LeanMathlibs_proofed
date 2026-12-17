import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianAndRescaling
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TriangularBasis

variable {T : Type u} [CommRing T] {e : ℕ}

def TotalDegreeLt (n : ℕ) (p : MvPolynomial (Fin e) T) : Prop := ∀ d : Fin e →₀ ℕ, n ≤ d.degree → p.coeff d = 0

def HasLeadingMonomial (d : Fin e →₀ ℕ) (p : MvPolynomial (Fin e) T) : Prop := TotalDegreeLt d.degree (p - monomial d 1)

theorem TotalDegreeLt.add {n : ℕ} {p r : MvPolynomial (Fin e) T} (hp : TotalDegreeLt n p) (hr : TotalDegreeLt n r) : TotalDegreeLt n (p + r) := by
  intro d hd; simp [hp d hd, hr d hd]

theorem TotalDegreeLt.mul {a b : ℕ} {p r : MvPolynomial (Fin e) T} (hp : TotalDegreeLt (a + 1) p) (hr : TotalDegreeLt b r) :
    TotalDegreeLt (a + b) (p * r) := by
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = d := by simpa using hx
  have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← hx', map_add]
  by_cases h : a + 1 ≤ x.1.degree
  · rw [hp _ h, zero_mul]
  · rw [hr x.2 (by omega), mul_zero]

theorem totalDegreeLt_monomial (d : Fin e →₀ ℕ) : TotalDegreeLt (d.degree + 1) (monomial d (1 : T)) := by
  intro d' hd
  rw [coeff_monomial, if_neg]
  rintro rfl
  omega

theorem HasLeadingMonomial.totalDegreeLt_degree_add_one {d : Fin e →₀ ℕ} {p : MvPolynomial (Fin e) T} (h : HasLeadingMonomial d p) : TotalDegreeLt (d.degree + 1) p := by
  have h1 : TotalDegreeLt (d.degree + 1) (p - monomial d 1) := fun x hx => h x (by omega)
  simpa using h1.add (totalDegreeLt_monomial d)

theorem HasLeadingMonomial.mul {d d' : Fin e →₀ ℕ} {p r : MvPolynomial (Fin e) T} (hp : HasLeadingMonomial d p) (hr : HasLeadingMonomial d' r) :
    HasLeadingMonomial (d + d') (p * r) := by
  have h1 : TotalDegreeLt (d'.degree + d.degree) ((r) * (p - monomial d 1)) := hr.totalDegreeLt_degree_add_one.mul hp
  have h2 : TotalDegreeLt (d.degree + d'.degree) (monomial d (1 : T) * (r - monomial d' 1)) := (totalDegreeLt_monomial d).mul hr
  have h3 := (h1.add (by rwa [add_comm] at h2 : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TriangularBasis.TotalDegreeLt (d'.degree + d.degree) _))
  unfold HasLeadingMonomial
  rw [map_add, add_comm d.degree]
  have h4 : p * r - monomial (d + d') 1 =
      r * (p - monomial d 1) + monomial d (1 : T) * (r - monomial d' 1) := by
    have : monomial (d + d') (1 : T) = monomial d 1 * monomial d' 1 := by
      rw [monomial_mul, one_mul]
    rw [this]; ring
  rwa [h4]

theorem hasLeadingMonomial_one : HasLeadingMonomial (0 : Fin e →₀ ℕ) (1 : MvPolynomial (Fin e) T) := by
  intro d _
  have h : monomial (0 : Fin e →₀ ℕ) (1 : T) = 1 := by rw [monomial_zero']; exact C_1
  rw [h, sub_self, MvPolynomial.coeff_zero_apply]

theorem HasLeadingMonomial.pow {d : Fin e →₀ ℕ} {p : MvPolynomial (Fin e) T} (h : HasLeadingMonomial d p) (n : ℕ) :
    HasLeadingMonomial (n • d) (p ^ n) := by
  induction n with
  | zero => simpa using hasLeadingMonomial_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

theorem hasLeadingMonomial_prod {ι : Type*} (s : Finset ι) (d : ι → Fin e →₀ ℕ) (p : ι → MvPolynomial (Fin e) T)
    (h : ∀ i ∈ s, HasLeadingMonomial (d i) (p i)) : HasLeadingMonomial (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLeadingMonomial_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem hasLeadingMonomial_X (i : Fin e) : HasLeadingMonomial (Finsupp.single i 1) (X i : MvPolynomial (Fin e) T) := by
  intro d _
  simp [X]

theorem top_le_span_of_hasLeadingMonomial (b : (Fin e →₀ ℕ) → MvPolynomial (Fin e) T) (hb : ∀ K, HasLeadingMonomial K (b K)) :
    ⊤ ≤ Submodule.span T (Set.range b) := by
  have key : ∀ n (d : Fin e →₀ ℕ), d.degree = n → monomial d (1 : T) ∈ Submodule.span T (Set.range b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      have hl : b d - monomial d 1 ∈ Submodule.span T (Set.range b) := by
        rw [as_sum (b d - monomial d 1)]
        refine Submodule.sum_mem _ fun x hx => ?_
        have hx' : x.degree < n := by
          by_contra hc
          exact (mem_support_iff.mp hx) (hb d x (by omega))
        have : monomial x (coeff x (b d - monomial d 1)) =
            coeff x (b d - monomial d (1 : T)) • monomial x (1 : T) := by
          rw [smul_monomial]; simp
        rw [this]
        exact Submodule.smul_mem _ _ (ih _ hx' x rfl)
      have hbd : b d ∈ Submodule.span T (Set.range b) := Submodule.subset_span ⟨d, rfl⟩
      simpa using Submodule.sub_mem _ hbd hl
  intro p _
  rw [as_sum p]
  refine Submodule.sum_mem _ fun x _ => ?_
  have : monomial x (coeff x p) = coeff x p • monomial x (1 : T) := by
    rw [smul_monomial]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (key _ x rfl)

theorem linearIndependent_of_hasLeadingMonomial (b : (Fin e →₀ ℕ) → MvPolynomial (Fin e) T) (hb : ∀ K, HasLeadingMonomial K (b K)) :
    LinearIndependent T b := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image l.support (fun d => d.degree) hs
  have hc : coeff K (Finsupp.linearCombination T b l) = l K := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum, Finset.sum_eq_single K]
    · have := hb K K le_rfl
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, if_pos rfl, sub_eq_zero] at this
      simp [AddMonoidAlgebra.coeff_smul_apply, this]
    · intro d hd hdK
      have := hb d K (hmax d hd)
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_monomial, if_neg hdK, sub_zero] at this
      simp [AddMonoidAlgebra.coeff_smul_apply, this]
    · intro h; exact absurd hK h
  rw [hl] at hc
  exact (Finsupp.mem_support_iff.mp hK) (by simpa using hc.symm)

section
variable (q : ℕ) (f : Fin e → MvPolynomial (Fin e) T)

noncomputable def triangularBasis (K : Fin e →₀ ℕ) : MvPolynomial (Fin e) T :=
  ∏ i, (f i ^ (K i / q) * X i ^ (K i % q))

theorem hasLeadingMonomial_triangularBasis (hf : ∀ i, HasLeadingMonomial (Finsupp.single i q) (f i)) (K : Fin e →₀ ℕ) : HasLeadingMonomial K (triangularBasis q f K) := by
  have h := hasLeadingMonomial_prod Finset.univ
    (fun i => (K i / q) • Finsupp.single i q + (K i % q) • Finsupp.single i 1)
    (fun i => f i ^ (K i / q) * X i ^ (K i % q))
    (fun i _ => ((hf i).pow _).mul ((hasLeadingMonomial_X i).pow _))
  have hK : ∑ i, ((K i / q) • Finsupp.single i q + (K i % q) • Finsupp.single i 1) = K := by
    have : ∀ i, ((K i / q) • Finsupp.single i q + (K i % q) • Finsupp.single i 1 : Fin e →₀ ℕ)
        = Finsupp.single i (K i) := by
      intro i
      rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add]
      simp [Nat.div_add_mod']
    simp_rw [this]
    exact Finsupp.univ_sum_single K
  rwa [hK] at h

theorem triangularBasis_mul (hq : 0 < q) (K : Fin e →₀ ℕ) (i : Fin e) :
    triangularBasis q f K * f i = triangularBasis q f (K + Finsupp.single i q) := by
  classical
  unfold triangularBasis
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : (K + Finsupp.single i q) i = K i + q := by simp
  have h2 : ∏ x ∈ Finset.univ.erase i, f x ^ (K x / q) * X x ^ (K x % q) =
      ∏ x ∈ Finset.univ.erase i, f x ^ ((K + Finsupp.single i q) x / q) *
        X x ^ ((K + Finsupp.single i q) x % q) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hji]
  rw [h1, Nat.add_div_right _ hq, Nat.add_mod_right, pow_succ, ← h2]
  ring

noncomputable def boxExponent (J : Fin e → Fin q) : Fin e →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ)

theorem boxExponent_apply (J : Fin e → Fin q) (i : Fin e) : boxExponent q J i = J i := rfl

theorem boxExponent_injective : Function.Injective (boxExponent (e := e) q) := by
  intro J J' h
  funext i
  exact Fin.ext (by simpa [boxExponent_apply] using DFunLike.congr_fun h i)

theorem triangularBasis_repr_boxExponent_eq_zero_of_mem_span (hq : 0 < q) (B : Module.Basis (Fin e →₀ ℕ) T (MvPolynomial (Fin e) T))
    (hB : ∀ K, B K = triangularBasis q f K) {x : MvPolynomial (Fin e) T}
    (hx : x ∈ Ideal.span (Set.range f)) (J : Fin e → Fin q) : B.repr x (boxExponent q J) = 0 := by
  classical
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have key : ∀ a ∈ Submodule.span T (Set.range B), B.repr (a * f i) (boxExponent q J) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨K, rfl⟩ := h
      rw [hB, triangularBasis_mul q f hq, ← hB, Module.Basis.repr_self, Finsupp.single_apply, if_neg]
      intro h
      have := DFunLike.congr_fun h i
      have hJ := (J i).2
      simp [boxExponent_apply] at this
      omega
    | zero => simp
    | add a a' _ _ h h' => rw [add_mul, map_add, Finsupp.add_apply, h, h', add_zero]
    | smul t a _ h => rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, h, smul_zero]
  exact key _ (by rw [B.span_eq]; trivial)

theorem free_and_finite_quotient_span_of_hasLeadingMonomial (hq : 0 < q) (hf : ∀ i, HasLeadingMonomial (Finsupp.single i q) (f i)) :
    Module.Free T (MvPolynomial (Fin e) T ⧸ Ideal.span (Set.range f)) ∧
    Module.Finite T (MvPolynomial (Fin e) T ⧸ Ideal.span (Set.range f)) := by
  classical
  have hl := hasLeadingMonomial_triangularBasis q f hf
  let B : Module.Basis (Fin e →₀ ℕ) T (MvPolynomial (Fin e) T) :=
    Module.Basis.mk (linearIndependent_of_hasLeadingMonomial _ hl) (top_le_span_of_hasLeadingMonomial _ hl)
  have hB : ∀ K, B K = triangularBasis q f K := fun K => by simp [B]
  let I := Ideal.span (Set.range f)
  let g := Ideal.Quotient.mkₐ T I
  let c : (Fin e → Fin q) → MvPolynomial (Fin e) T ⧸ I := fun J => g (triangularBasis q f (boxExponent q J))
  have hli : LinearIndependent T c := by
    rw [linearIndependent_iff]
    intro l hl0
    have h1 : c = g.toLinearMap ∘ (B ∘ boxExponent q) := by
      funext J; simp [c, hB]
    rw [h1, ← Finsupp.apply_linearCombination] at hl0
    have h2 : Finsupp.linearCombination T (B ∘ boxExponent q) l ∈ I := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp hl0
    ext J
    have h3 := triangularBasis_repr_boxExponent_eq_zero_of_mem_span q f hq B hB h2 J
    rw [← Finsupp.linearCombination_mapDomain, Module.Basis.repr_linearCombination,
      Finsupp.mapDomain_apply_of_injective (boxExponent_injective q)] at h3
    simpa using h3
  have hsp : ⊤ ≤ Submodule.span T (Set.range c) := by
    intro y _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have key : ∀ a ∈ Submodule.span T (Set.range B), g a ∈ Submodule.span T (Set.range c) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a h =>
        obtain ⟨K, rfl⟩ := h
        by_cases hK : ∀ i, K i < q
        · have : K = boxExponent q (fun i => ⟨K i, hK i⟩) := by ext i; rfl
          rw [hB]
          exact Submodule.subset_span ⟨fun i => ⟨K i, hK i⟩, by simp only [c, ← this]⟩
        · obtain ⟨i, hi⟩ := not_forall.mp hK
          replace hi := not_lt.mp hi
          have h1 : K = (K - Finsupp.single i q) + Finsupp.single i q := by
            ext j
            by_cases hj : j = i
            · subst hj; simp; omega
            · simp [Ne.symm hj]
          have h2 : triangularBasis q f K ∈ I := by
            rw [h1, ← triangularBasis_mul q f hq]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
          have h3 : g (B K) = 0 := by
            rw [hB]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
          rw [h3]; exact Submodule.zero_mem _
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a a' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
      | smul t a _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    exact key a (by rw [B.span_eq]; trivial)
  let B' := Module.Basis.mk hli hsp
  exact ⟨Module.Free.of_basis B', Module.Finite.of_basis B'⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TriangularBasis

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TriangularBasis

theorem quotientByMonicPowersFree : QuotientByMonicPowersFree := by
  intro T _ e q P hq hP
  refine free_and_finite_quotient_span_of_hasLeadingMonomial q (fun i => X i ^ q + P i) hq fun i => ?_
  have hm : (X i : MvPolynomial (Fin e) T) ^ q = monomial (Finsupp.single i q) 1 := X_pow_eq_monomial
  intro d hd
  rw [Finsupp.degree_single] at hd
  have : (X i ^ q + P i - monomial (Finsupp.single i q) (1 : T)) = P i := by rw [hm]; ring
  rw [this]
  rcases hP i with h | h
  · simp [h]
  · by_contra hc
    have h1 := le_totalDegree (mem_support_iff.mpr hc)
    have h2 : (d.sum fun _ e => e) = d.degree := by
      rw [Finsupp.degree_apply]; rfl
    omega

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
