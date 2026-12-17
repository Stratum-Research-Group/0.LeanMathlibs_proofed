import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

namespace NormalizationIntegralClosure
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isIntegral_mul_of_mul_coeff_mem {R T : Subalgebra Λ K} (hSubalgLe : R ≤ T) {x : K} (p : Polynomial T) (hp : p.Monic)
    (hx : Polynomial.eval₂ (algebraMap T K) x p = 0) (s : T) (hs : (s : K) ∈ R)
    (hc : ∀ i < p.natDegree, (s : K) * (p.coeff i : K) ∈ R) : IsIntegral R ((s : K) * x) := by
  have hq : (Polynomial.scaleRoots p s).Monic := (Polynomial.monic_scaleRoots_iff s).2 hp
  have hroot : Polynomial.eval₂ (algebraMap T K) (algebraMap T K s * x) (Polynomial.scaleRoots p s) = 0 :=
    Polynomial.scaleRoots_eval₂_eq_zero _ hx
  have hcoef : ∀ i, (((Polynomial.scaleRoots p s).coeff i : T) : K) ∈ R := by
    intro i
    rw [Polynomial.coeff_scaleRoots, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hk, pow_succ]
      have e : (p.coeff i : K) * ((s : K) ^ k * s) = ((s : K) * p.coeff i) * (s : K) ^ k := by ring
      rw [e]; exact R.mul_mem (hc i hi) (R.pow_mem hs k)
    · subst hi
      rw [Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, Subalgebra.coe_one]
      exact R.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, Subalgebra.coe_zero, zero_mul]
      exact R.zero_mem
  let f : R →+* T := (Subalgebra.inclusion hSubalgLe).toRingHom
  have hl : Polynomial.scaleRoots p s ∈ Polynomial.lifts f :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hcoef i⟩, rfl⟩
  obtain ⟨q', hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  refine ⟨q', hmon, ?_⟩
  have e : (algebraMap T K).comp f = algebraMap R K := by ext; rfl
  rw [← e, ← Polynomial.eval₂_map, hmap]
  exact hroot

theorem isFractionRing_of_forall_eq_div (R : Subalgebra Λ K) (h : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) :
    IsFractionRing R K := by
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro y
    rw [isUnit_iff_ne_zero]
    intro h0
    have : (y : R) = 0 := Subtype.ext h0
    exact nonZeroDivisors.coe_ne_zero y this
  · intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h z
    have hb' : (⟨b, hb⟩ : R) ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_of_ne_zero (fun h0 => hb0 (congrArg Subtype.val h0))
    refine ⟨⟨⟨a, ha⟩, ⟨⟨b, hb⟩, hb'⟩⟩, ?_⟩
    show a / b * b = a
    exact div_mul_cancel₀ a hb0
  · intro x y hxy
    exact ⟨1, by rw [Subtype.ext hxy]⟩

theorem isIntegrallyClosed_of_forall_eq_div (R : Subalgebra Λ K) (h : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    (hR : ∀ x : K, IsIntegral R x → x ∈ R) : IsIntegrallyClosed R := by
  letI := isFractionRing_of_forall_eq_div R h
  exact (isIntegrallyClosed_iff K).mpr fun {x} hx => ⟨⟨x, hR x hx⟩, rfl⟩

theorem integrallyClosed_localizationAt (A : Subalgebra Λ K) (hA : ∀ x : K, IsIntegral A x → x ∈ A) (q : Ideal A)
    (hq : q.IsPrime) : ∀ x : K, IsIntegral (localizationAt A q) x → x ∈ localizationAt A q := by
  rintro x ⟨p, hp, hx⟩
  have hden : ∀ i, ∃ b : A, b ∉ q ∧ ((p.coeff i : localizationAt A q) : K) * (b : K) ∈ A := by
    intro i
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt A q hq _ (p.coeff i).2
    exact ⟨b, hb, e ▸ a.2⟩
  choose b hbq hbA using hden
  have h1 : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h)
  have hsq : (∏ i ∈ Finset.range p.natDegree, b i) ∉ q :=
    Finset.prod_induction _ (fun a => a ∉ q) (fun a c ha hc => hq.mul_notMem ha hc) h1 (fun i _ => hbq i)
  set s : A := ∏ i ∈ Finset.range p.natDegree, b i with hs
  have hsL : (s : K) ∈ localizationAt A q := le_localizationAt A q s.2
  have hc : ∀ i < p.natDegree, ((⟨(s : K), hsL⟩ : localizationAt A q) : K) * (p.coeff i : K) ∈ A := by
    intro i hi
    have e : (s : K) = ((∏ j ∈ (Finset.range p.natDegree).erase i, b j : A) : K) * (b i : K) := by
      rw [← Subalgebra.coe_mul, Finset.prod_erase_mul _ _ (Finset.mem_range.2 hi)]
    show (s : K) * (p.coeff i : K) ∈ A
    rw [e, mul_assoc, mul_comm (b i : K)]
    exact A.mul_mem (∏ j ∈ (Finset.range p.natDegree).erase i, b j).2 (hbA i)
  have hint := isIntegral_mul_of_mul_coeff_mem (le_localizationAt A q) p hp hx ⟨(s : K), hsL⟩ s.2 hc
  have hsx : (s : K) * x ∈ A := hA _ hint
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_notMem hsq
  have e : x = ((s : K) * x) * (s : K)⁻¹ := by field_simp
  rw [e]
  exact (localizationAt A q).mul_mem (le_localizationAt A q hsx) (inv_mem_localizationAt A q hsq)

theorem le_normalization_adjoin_union_div (R1 : Subalgebra Λ K) (f0 : K) (I1 : Set K) :
    R1 ≤ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1)) := by
  intro r hr
  apply Algebra.subset_adjoin
  have hm : r ∈ Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1) := Algebra.subset_adjoin (Or.inl hr)
  exact isIntegral_algebraMap (R := Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1)) (x := ⟨r, hm⟩)

theorem div_mem_normalize_adjoin (R1 : Subalgebra Λ K) (f0 : K) (I1 : Set K) {g : K} (hg : g ∈ I1) :
    g / f0 ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1)) := by
  apply Algebra.subset_adjoin
  have hm : g / f0 ∈ Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1) :=
    Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
  exact isIntegral_algebraMap (R := Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1)) (x := ⟨_, hm⟩)

theorem isIntegral_of_mem_normalization {baseAlgebra : Subalgebra Λ K} {x : K} (hx : x ∈ normalization baseAlgebra) : IsIntegral baseAlgebra x := by
  have hle : normalization baseAlgebra ≤ (integralClosure baseAlgebra K).restrictScalars Λ := Algebra.adjoin_le (fun y hy => hy)
  exact hle hx

theorem exists_mul_pow_mem_of_mem_normalize (R1 : Subalgebra Λ K) (hR1 : ∀ x : K, IsIntegral R1 x → x ∈ R1) {f0 : K} (hf0 : f0 ∈ R1)
    {I1 : Set K} (hI1 : I1 ⊆ R1) :
    ∀ x ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1)), ∃ M : ℕ, x * f0 ^ M ∈ R1 := by
  set baseAlgebra := Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / f0) '' I1) with hA0
  have hR1A0 : R1 ≤ baseAlgebra := fun r hr => Algebra.subset_adjoin (Or.inl hr)
  have hD : ∀ y ∈ baseAlgebra, ∃ D : ℕ, f0 ^ D * y ∈ R1 := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨g, hg, rfl⟩
      · exact ⟨0, by simpa using hy⟩
      · refine ⟨1, ?_⟩
        by_cases h0 : f0 = 0
        · simp [h0]
        · have e : f0 ^ 1 * (g / f0) = g := by field_simp
          rw [e]; exact hI1 hg
    | algebraMap c => exact ⟨0, by simpa using R1.algebraMap_mem c⟩
    | add y z _ _ hy hz =>
      obtain ⟨D1, h1⟩ := hy
      obtain ⟨D2, h2⟩ := hz
      refine ⟨D1 + D2, ?_⟩
      have e : f0 ^ (D1 + D2) * (y + z) = f0 ^ D2 * (f0 ^ D1 * y) + f0 ^ D1 * (f0 ^ D2 * z) := by ring
      rw [e]
      exact R1.add_mem (R1.mul_mem (R1.pow_mem hf0 _) h1) (R1.mul_mem (R1.pow_mem hf0 _) h2)
    | mul y z _ _ hy hz =>
      obtain ⟨D1, h1⟩ := hy
      obtain ⟨D2, h2⟩ := hz
      refine ⟨D1 + D2, ?_⟩
      have e : f0 ^ (D1 + D2) * (y * z) = (f0 ^ D1 * y) * (f0 ^ D2 * z) := by ring
      rw [e]; exact R1.mul_mem h1 h2
  intro x hx
  obtain ⟨p, hp, hpx⟩ := isIntegral_of_mem_normalization hx
  have hc : ∀ i, ∃ D : ℕ, f0 ^ D * (p.coeff i : K) ∈ R1 := fun i => hD _ (p.coeff i).2
  choose D hDc using hc
  set N := ∑ i ∈ Finset.range p.natDegree, D i with hN
  have hsA : f0 ^ N ∈ baseAlgebra := hR1A0 (R1.pow_mem hf0 N)
  have hcc : ∀ i < p.natDegree, ((⟨f0 ^ N, hsA⟩ : baseAlgebra) : K) * (p.coeff i : K) ∈ R1 := by
    intro i hi
    have hle : D i ≤ N := Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_range.2 hi)
    show f0 ^ N * (p.coeff i : K) ∈ R1
    have e : f0 ^ N * (p.coeff i : K) = f0 ^ (N - D i) * (f0 ^ D i * (p.coeff i : K)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e]; exact R1.mul_mem (R1.pow_mem hf0 _) (hDc i)
  have hint := isIntegral_mul_of_mul_coeff_mem hR1A0 p hp hpx ⟨f0 ^ N, hsA⟩ (R1.pow_mem hf0 N) hcc
  exact ⟨N, by rw [mul_comm]; exact hR1 _ hint⟩

section
variable (R1 : Subalgebra Λ K) [IsFractionRing R1 K] {l : ℕ} (f : Fin (l + 1) → R1)

noncomputable abbrev adjoinQuotients : Subalgebra R1 (FractionRing R1) :=
  Algebra.adjoin R1 (Set.range fun i => algebraMap R1 (FractionRing R1) (f i) / algebraMap R1 (FractionRing R1) (f 0))

noncomputable abbrev integralClosureAdjoin : Subalgebra (adjoinQuotients R1 f) (FractionRing R1) := integralClosure (adjoinQuotients R1 f) (FractionRing R1)

abbrev adjoinQuotientsInField : Subalgebra R1 K := Algebra.adjoin R1 (Set.range fun i => (f i : K) / (f 0 : K))

noncomputable abbrev fractionRingEquiv : FractionRing R1 ≃ₐ[R1] K := IsLocalization.algEquiv (nonZeroDivisors R1) (FractionRing R1) K

theorem symm_coe_eq_algebraMap (r : R1) : (fractionRingEquiv R1).symm (r : K) = algebraMap R1 (FractionRing R1) r :=
  (fractionRingEquiv R1).symm.commutes r

theorem fractionRingEquiv_symm_mem_adjoinQuotients : ∀ y ∈ adjoinQuotientsInField R1 f, (fractionRingEquiv R1).symm y ∈ adjoinQuotients R1 f := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    apply Algebra.subset_adjoin
    refine ⟨i, ?_⟩
    simp only
    rw [map_div₀, symm_coe_eq_algebraMap, symm_coe_eq_algebraMap]
  | algebraMap r =>
    have e : (fractionRingEquiv R1).symm (algebraMap R1 K r) = algebraMap R1 (FractionRing R1) r := (fractionRingEquiv R1).symm.commutes r
    rw [e]; exact Subalgebra.algebraMap_mem _ r
  | add y z _ _ hy hz => rw [map_add]; exact Subalgebra.add_mem _ hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact Subalgebra.mul_mem _ hy hz

theorem div_mem_of_mem_spanIn {g : K} (hg : g ∈ spanIn R1 (Set.range fun i => (f i : K))) : g / (f 0 : K) ∈ adjoinQuotientsInField R1 f := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => rw [zero_div]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem (adjoinQuotientsInField R1 f) r) hx

variable {I1 : Set K} (hI1 : I1 ⊆ spanIn R1 (Set.range fun i => (f i : K)))
include hI1

theorem adjoin_div_le_restrictScalars : Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I1) ≤ (adjoinQuotientsInField R1 f).restrictScalars Λ := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨g, hg, rfl⟩)
  · exact Subalgebra.algebraMap_mem (adjoinQuotientsInField R1 f) (⟨x, hx⟩ : R1)
  · exact div_mem_of_mem_spanIn R1 f (hI1 hg)

theorem fractionRingEquiv_symm_mem_integralClosureAdjoin : ∀ b ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I1)),
    (fractionRingEquiv R1).symm b ∈ integralClosureAdjoin R1 f := by
  intro b hb
  set baseAlgebra := Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I1)
  have hint : IsIntegral baseAlgebra b := isIntegral_of_mem_normalization hb
  let φ : baseAlgebra →+* adjoinQuotients R1 f :=
    RingHom.codRestrict ((fractionRingEquiv R1).symm.toRingHom.comp (baseAlgebra.val : baseAlgebra →ₐ[Λ] K).toRingHom) (adjoinQuotients R1 f)
      (fun a => fractionRingEquiv_symm_mem_adjoinQuotients R1 f _ (adjoin_div_le_restrictScalars R1 f hI1 a.2))
  have hcomp : (algebraMap (adjoinQuotients R1 f) (FractionRing R1)).comp φ =
      (fractionRingEquiv R1).symm.toRingHom.comp (algebraMap baseAlgebra K) := by
    ext a; rfl
  exact IsIntegral.map_of_comp_eq φ (fractionRingEquiv R1).symm.toRingHom hcomp hint

noncomputable def normalizationToIntegralClosure :
    normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I1)) →+* integralClosureAdjoin R1 f :=
  RingHom.codRestrict ((fractionRingEquiv R1).symm.toRingHom.comp
    ((normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I1))).val).toRingHom) (integralClosureAdjoin R1 f)
    (fun b => fractionRingEquiv_symm_mem_integralClosureAdjoin R1 f hI1 b b.2)

theorem normalizationToIntegralClosure_apply_of_mem {r : K} (hr : r ∈ R1)
    (hrB : r ∈ normalization (Algebra.adjoin Λ ((R1 : Set K) ∪ (fun g => g / (f 0 : K)) '' I1))) :
    (normalizationToIntegralClosure R1 f hI1 ⟨r, hrB⟩ : FractionRing R1) = algebraMap R1 (FractionRing R1) ⟨r, hr⟩ := by
  show (fractionRingEquiv R1).symm r = _
  exact symm_coe_eq_algebraMap R1 ⟨r, hr⟩

end

end NormalizationIntegralClosure
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
