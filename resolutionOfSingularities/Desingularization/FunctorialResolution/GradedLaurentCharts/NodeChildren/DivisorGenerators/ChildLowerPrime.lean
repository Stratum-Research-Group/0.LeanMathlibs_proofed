import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildGoodTerms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalOfIteratedInversion
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLowerPrime
universe u

section

open AddMonoidAlgebra Polynomial

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.isIntegrallyClosed_chart {C : Subalgebra A (FractionRing A)} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {s : ℕ}
    {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {cπ : FractionRing A} {nπ : Fin r → ℤ} {τ : Fin r → FractionRing A}
    {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG)
    (hFK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField R)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _)) :
    ∀ x : FractionRing A, IsIntegral C x → x ∈ C := by
  intro x hx
  have hCR : ∀ y ∈ C, AddMonoidAlgebra.single 0 y ∈ R := fun y hy => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hy
  have h : (algebraMap R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hCR) =
      (algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).comp (algebraMap C (FractionRing A)) :=
    RingHom.ext fun _ => rfl
  have hi := IsIntegral.map_of_comp_eq (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hCR) (algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) h hx
  have hn := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosure_eq_self_of_iteratedInversion k (FractionRing A) r R s zG cπ nπ τ Dset dG hI hFK
  have hm : AddMonoidAlgebra.single 0 x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent R := by
    show _ ∈ (integralClosure R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).restrictScalars k
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]; exact hi
  rw [hn] at hm
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hC hm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.exists_pow_mul_mem_of_mem_adjoin {C : Subalgebra A (FractionRing A)} {G : Set (FractionRing A)} (hG : G ⊆ C)
    {g : FractionRing A} (hgC : g ∈ C) (hg : g ≠ 0) {b : FractionRing A}
    (hb : b ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G)) :
    ∃ M : ℕ, g ^ M * b ∈ C := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨x, hxG, rfl⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, Ring.inverse_eq_inv]
      show g * (x * g⁻¹) ∈ C
      rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
      exact hG hxG
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact C.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    refine ⟨M + M', ?_⟩
    have e : g ^ (M + M') * (x + y) = g ^ M' * (g ^ M * x) + g ^ M * (g ^ M' * y) := by ring
    rw [e]
    exact C.add_mem (C.mul_mem (C.pow_mem hgC _) hM) (C.mul_mem (C.pow_mem hgC _) hM')
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    refine ⟨M + M', ?_⟩
    have e : g ^ (M + M') * (x * y) = (g ^ M * x) * (g ^ M' * y) := by ring
    rw [e]; exact C.mul_mem hM hM'

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.pow_mul_mem_mono {C : Subalgebra A (FractionRing A)} {g b : FractionRing A} (hgC : g ∈ C) {M M' : ℕ}
    (hMM : M ≤ M') (h : g ^ M * b ∈ C) : g ^ M' * b ∈ C := by
  rw [← Nat.sub_add_cancel hMM, pow_add, mul_assoc]
  exact C.mul_mem (C.pow_mem hgC _) h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.exists_pow_mul_mem_of_mem_normalizedBlowup {C : Subalgebra A (FractionRing A)} (hic : ∀ x : FractionRing A, IsIntegral C x → x ∈ C)
    {G : Set (FractionRing A)} (hG : G ⊆ C) {g : FractionRing A} (hgC : g ∈ C) (hg : g ≠ 0) {y : FractionRing A}
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g) : ∃ M : ℕ, g ^ M * y ∈ C := by
  classical
  set B := Algebra.adjoin A ((C : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G) with hB
  have hCB : C ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hy' : IsIntegral B y := by
    have := hy
    unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra at this
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨p, hpm, hp⟩ := hy'
  choose Mf hMf using fun i : ℕ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.exists_pow_mul_mem_of_mem_adjoin hG hgC hg (p.coeff i).2
  set M := ∑ i ∈ Finset.range (p.natDegree + 1), Mf i with hM
  have hle : ∀ i ≤ p.natDegree, Mf i ≤ M := fun i hi =>
    Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  let sB : B := ⟨g ^ M, B.pow_mem (hCB hgC) M⟩
  have hq0 := scaleRoots_eval₂_eq_zero (algebraMap B (FractionRing A)) (s := sB) hp
  have hqm : (p.scaleRoots sB).Monic := (monic_scaleRoots_iff sB).2 hpm
  have hcoeff : ∀ i, (((p.scaleRoots sB).coeff i : B) : FractionRing A) ∈ C := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - i = j + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hj, pow_succ]
      have h1 : g ^ M * (p.coeff i : FractionRing A) ∈ C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.pow_mul_mem_mono hgC (hle i hi.le) (hMf i)
      have e : ((p.coeff i * (sB ^ j * sB) : B) : FractionRing A) =
          (g ^ M * (p.coeff i : FractionRing A)) * (g ^ M) ^ j := by
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, sB]; ring
      rw [e]; exact C.mul_mem h1 (C.pow_mem (C.pow_mem hgC M) j)
    · subst hi
      rw [Nat.sub_self, pow_zero, mul_one]
      have : p.coeff p.natDegree = 1 := hpm
      rw [this]; exact C.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]; exact C.zero_mem
  have hlift : p.scaleRoots sB ∈ lifts (Subalgebra.inclusion hCB : C →ₐ[A] B).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoeff i⟩, rfl⟩
  obtain ⟨q, hqmap, -, hqm'⟩ := lifts_and_natDegree_eq_and_monic hlift hqm
  refine ⟨M, hic _ ⟨q, hqm', ?_⟩⟩
  have e : (algebraMap B (FractionRing A)).comp (Subalgebra.inclusion hCB : C →ₐ[A] B).toRingHom =
      algebraMap C (FractionRing A) := RingHom.ext fun _ => rfl
  rw [← e, ← eval₂_map, hqmap]
  exact hq0

section

variable {C C' : Subalgebra A (FractionRing A)} (hle : C ≤ C') (Q' : Ideal C') [hQ' : Q'.IsPrime] (Q₀ : Ideal C)
  (hloc : ∀ y : C', ∃ t : C, t ∉ Q'.comap (Subalgebra.inclusion hle) ∧ ∃ w : C,
    (t : FractionRing A) * (y : FractionRing A) = w)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime : Ideal C' where
  carrier := {y | ∃ t : C, t ∉ Q'.comap (Subalgebra.inclusion hle) ∧ ∃ z ∈ Q₀,
    (t : FractionRing A) * (y : FractionRing A) = z}
  add_mem' := by
    rintro a b ⟨t, ht, z, hz, he⟩ ⟨t', ht', z', hz', he'⟩
    refine ⟨t * t', fun hm => ?_, t' * z + t * z', Q₀.add_mem (Q₀.mul_mem_left _ hz) (Q₀.mul_mem_left _ hz'), ?_⟩
    · rcases (Ideal.IsPrime.comap (Subalgebra.inclusion hle) (hK := hQ')).mem_or_mem hm with h | h
      · exact ht h
      · exact ht' h
    · simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      rw [← he, ← he']; ring
  zero_mem' := ⟨1, fun h => (Ideal.IsPrime.comap (Subalgebra.inclusion hle) (hK := hQ')).ne_top
      ((Ideal.eq_top_iff_one _).2 h), 0, Q₀.zero_mem, by simp⟩
  smul_mem' := by
    rintro c y ⟨t, ht, z, hz, he⟩
    obtain ⟨t', ht', w, hw⟩ := hloc c
    refine ⟨t' * t, fun hm => ?_, w * z, Q₀.mul_mem_left _ hz, ?_⟩
    · rcases (Ideal.IsPrime.comap (Subalgebra.inclusion hle) (hK := hQ')).mem_or_mem hm with h | h
      · exact ht' h
      · exact ht h
    · simp only [smul_eq_mul, Subalgebra.coe_mul]
      rw [← hw, ← he]; ring

variable {Q₀}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime_isPrime [hQ₀ : Q₀.IsPrime] (hQ₀Q : Q₀ ≤ Q'.comap (Subalgebra.inclusion hle)) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime hle Q' Q₀ hloc).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {a b} hab => ?_⟩
  · obtain ⟨t, ht, z, hz, he⟩ := (Ideal.eq_top_iff_one _).1 htop
    have : t = z := Subtype.ext (by rw [← he]; simp)
    exact ht (hQ₀Q (this ▸ hz))
  · obtain ⟨t, ht, z, hz, he⟩ := hab
    obtain ⟨ta, hta, wa, hwa⟩ := hloc a
    obtain ⟨tb, htb, wb, hwb⟩ := hloc b
    have e : t * (wa * wb) = ta * tb * z := Subtype.ext (by
      simp only [Subalgebra.coe_mul]
      rw [← hwa, ← hwb, ← he]; simp only [Subalgebra.coe_mul]; ring)
    have hm : t * (wa * wb) ∈ Q₀ := e ▸ Q₀.mul_mem_left _ hz
    rcases hQ₀.mem_or_mem hm with h | h
    · exact absurd (hQ₀Q h) ht
    · rcases hQ₀.mem_or_mem h with h | h
      · exact Or.inl ⟨ta, hta, wa, h, hwa⟩
      · exact Or.inr ⟨tb, htb, wb, h, hwb⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime_le (hQ₀Q : Q₀ ≤ Q'.comap (Subalgebra.inclusion hle)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime hle Q' Q₀ hloc ≤ Q' := by
  rintro y ⟨t, ht, z, hz, he⟩
  have e : Subalgebra.inclusion hle t * y = Subalgebra.inclusion hle z := Subtype.ext (by simpa using he)
  have hz' : Subalgebra.inclusion hle z ∈ Q' := hQ₀Q hz
  rw [← e] at hz'
  exact (hQ'.mem_or_mem hz').resolve_left ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_extendedPrime {x : C} (hx : x ∈ Q₀) : Subalgebra.inclusion hle x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime hle Q' Q₀ hloc :=
  ⟨1, fun h => hQ'.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h)), x, hx, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_of_mem_extendedPrime [hQ₀ : Q₀.IsPrime] (hQ₀Q : Q₀ ≤ Q'.comap (Subalgebra.inclusion hle)) {x : C}
    (hx : Subalgebra.inclusion hle x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime hle Q' Q₀ hloc) : x ∈ Q₀ := by
  obtain ⟨t, ht, z, hz, he⟩ := hx
  have e : t * x = z := Subtype.ext (by simpa using he)
  rcases hQ₀.mem_or_mem (e ▸ hz) with h | h
  · exact absurd (hQ₀Q h) ht
  · exact h

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLowerPrime
