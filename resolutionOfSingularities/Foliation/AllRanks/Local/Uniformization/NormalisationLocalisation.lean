import Foliation.AllRanks.Local.Uniformization.SpreadingStatements
import Foliation.AllRanks.Local.Assembly.NormalisationLocalRingsConjugate
import Foliation.AllRanks.Local.Slicing.StronglyGoodRenamingReduction
import Foliation.AllRanks.Local.Slicing.JacobianDataForDescent
import Foliation.AllRanks.Local.Slicing.LocalizeIndEtale

universe u

namespace Foliation.AllRanks.Local.Uniformization

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locAt_eq_of_frac {S T : Subalgebra k E} (hST : S ≤ T)
    (hden : ∀ z ∈ T, ∃ b ∈ S, ∃ s ∈ S, s ≠ 0 ∧ s⁻¹ ∈ T ∧ z = b / s) (M : Ideal T) :
    localizationAt T M = localizationAt S (M.comap (Subalgebra.inclusion hST)) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨a, b, hb, rfl⟩
    obtain ⟨a', ha', s, hs, hs0, hsT, hae⟩ := hden a a.2
    obtain ⟨b', hb', t, ht, ht0, htT, hbe⟩ := hden b b.2
    have hb0 : (b : E) ≠ 0 := fun h => hb (by
      have : b = 0 := Subtype.ext h
      rw [this]; exact M.zero_mem)
    have hb'0 : b' ≠ 0 := by
      intro h; apply hb0; rw [hbe, h, zero_div]
    have hb'e : b' = (b : E) * t := by rw [hbe]; field_simp
    have hnot : Subalgebra.inclusion hST (⟨b' * s, S.mul_mem hb' hs⟩ : S) ∉ M := by
      intro hin
      apply hb
      have h1 : (⟨b' * s, T.mul_mem (hST hb') (hST hs)⟩ : T) * ⟨t⁻¹, htT⟩ * ⟨s⁻¹, hsT⟩ ∈ M :=
        M.mul_mem_right _ (M.mul_mem_right _ hin)
      have h2 : (⟨b' * s, T.mul_mem (hST hb') (hST hs)⟩ : T) * ⟨t⁻¹, htT⟩ * ⟨s⁻¹, hsT⟩ = b := by
        apply Subtype.ext
        show b' * s * t⁻¹ * s⁻¹ = (b : E)
        rw [hb'e]; field_simp
      rwa [h2] at h1
    apply Algebra.subset_adjoin
    refine ⟨⟨a' * t, S.mul_mem ha' ht⟩, ⟨b' * s, S.mul_mem hb' hs⟩, hnot, ?_⟩
    show (a : E) / (b : E) = a' * t / (b' * s)
    rw [hae, hb'e]
    field_simp
  · apply Algebra.adjoin_le
    rintro _ ⟨a, b, hb, rfl⟩
    exact Algebra.subset_adjoin ⟨Subalgebra.inclusion hST a, Subalgebra.inclusion hST b, hb, rfl⟩

theorem span_range_unit_mul {O : Type*} [CommRing O] {ι : Type*} (x u : ι → O) (hu : ∀ i, IsUnit (u i)) :
    Ideal.span (Set.range fun i => u i * x i) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := hu i
    have : x i = (↑v⁻¹ : O) * (u i * x i) := by rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem isPartOfRegularSystem_unit_mul_iff {O : Type*} [CommRing O] [IsLocalRing O] {ι : Type*} [Fintype ι] (x u : ι → O)
    (hu : ∀ i, IsUnit (u i)) : CodimOne.Local.Statement.IsPartOfRegularSystem (fun i => u i * x i) ↔ CodimOne.Local.Statement.IsPartOfRegularSystem x := by
  unfold CodimOne.Local.Statement.IsPartOfRegularSystem
  simp only [Ideal.span_union, span_range_unit_mul x u hu]

theorem regular_boundary_isFreeStronglyGoodAt_congr {S₁ S₂ : Subalgebra k E} (h : S₁ = S₂) (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) {r : ℕ} (n : Fin r → E) :
    (∃ _ : IsRegularLocalRing S₁, ∃ nb : Fin r → S₁, (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧
      IsFreeStronglyGoodAt K F S₁ nb) →
    (∃ _ : IsRegularLocalRing S₂, ∃ nb : Fin r → S₂, (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧
      IsFreeStronglyGoodAt K F S₂ nb) := by
  subst h; exact id

end Gen

section Onor

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem mem_kprime_of_mem {r : ℕ} (n : Fin r → E) (m : ℕ) {z : E} (hz : z ∈ K) : z ∈ kummerExtension K n m :=
  (IntermediateField.adjoin K _).algebraMap_mem (⟨z, hz⟩ : K)

theorem n_mem_kprime {r : ℕ} (n : Fin r → E) (m : ℕ) (i : Fin r) : n i ∈ kummerExtension K n m :=
  IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)

theorem le_onor (O : Subalgebra k E) (hOK : ∀ z ∈ O, z ∈ K) {r : ℕ} (n : Fin r → E) (m : ℕ) :
    O ≤ kummerNormalization K O n m := fun z hz =>
  ⟨(isIntegral_algebraMap : IsIntegral O (algebraMap O E ⟨z, hz⟩)), mem_kprime_of_mem K n m (hOK z hz)⟩

theorem locAt_subset_field (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) : ∀ z ∈ localizationAt A q, z ∈ K := by
  intro z hz
  have : localizationAt A q ≤ K.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨a, b, -, rfl⟩; exact K.div_mem (hAK a a.2) (hAK b b.2))
  exact this hz

theorem locAt_le_onor (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) {r : ℕ} (n : Fin r → E)
    (m : ℕ) : localizationAt A q ≤ kummerNormalization K (localizationAt A q) n m :=
  le_onor K _ (locAt_subset_field K A hAK q) n m

theorem onor_le_onor_locAt (A : Subalgebra k E) (q : Ideal A) (hq : q.IsPrime) {r : ℕ} (n : Fin r → E) (m : ℕ) :
    kummerNormalization K A n m ≤ kummerNormalization K (localizationAt A q) n m := by
  intro z hz
  refine ⟨?_, hz.2⟩
  letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion (Slicing.le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A q) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsIntegral A z := hz.1
  exact h.tower_top

theorem onor_isIntegral (O : Subalgebra k E) {r : ℕ} (n : Fin r → E) (m : ℕ) (hle : O ≤ kummerNormalization K O n m) :
    letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    Algebra.IsIntegral O (kummerNormalization K O n m) := by
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  constructor
  intro x
  let jL : kummerNormalization K O n m →ₐ[O] E :=
    { (kummerNormalization K O n m).val.toRingHom with commutes' := fun _ => rfl }
  have hx : IsIntegral O (x : E) := x.2.1
  exact (isIntegral_algHom_iff jL (fun a b h => Subtype.ext h)).1 hx

theorem exists_den_of_mem_onor_locAt (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) (hq : q.IsPrime) {r : ℕ}
    (n : Fin r → E) (m : ℕ) :
    ∀ z ∈ kummerNormalization K (localizationAt A q) n m, ∃ b ∈ kummerNormalization K A n m, ∃ s : A, s ∉ q ∧ z = b / s := by
  intro z hz
  letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion (Slicing.le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A q) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := Slicing.isLocalization_localizationAt A q hq
  have hzi : IsIntegral (localizationAt A q) z := hz.1
  obtain ⟨⟨s, hs⟩, hsz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl z hzi
  have hse : (⟨s, hs⟩ : q.primeCompl) • z = (s : E) * z := rfl
  rw [hse] at hsz
  have hs' : s ∉ q := hs
  have hs0 : (s : E) ≠ 0 := Slicing.coe_ne_zero_of_not_mem_prime A q hq hs'
  refine ⟨(s : E) * z, ⟨hsz, ?_⟩, s, hs', ?_⟩
  · exact (kummerExtension K n m).mul_mem (mem_kprime_of_mem K n m (hAK s s.2)) hz.2
  · field_simp

theorem inv_mem_onor (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) (hq : q.IsPrime) {r : ℕ}
    (n : Fin r → E) (m : ℕ) (s : A) (hs : s ∉ q) : (s : E)⁻¹ ∈ kummerNormalization K (localizationAt A q) n m :=
  locAt_le_onor K A hAK q n m ((Slicing.mem_localizationAt_iff A q hq _).2 ⟨1, s, hs, by simp⟩)

theorem locAt_onor_locAt_eq (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) (hq : q.IsPrime) {r : ℕ}
    (n : Fin r → E) (m : ℕ) (M : Ideal (kummerNormalization K (localizationAt A q) n m)) :
    localizationAt (kummerNormalization K (localizationAt A q) n m) M =
      localizationAt (kummerNormalization K A n m) (M.comap (Subalgebra.inclusion (onor_le_onor_locAt K A q hq n m))) := by
  refine locAt_eq_of_frac _ ?_ M
  intro z hz
  obtain ⟨b, hb, s, hs, rfl⟩ := exists_den_of_mem_onor_locAt K A hAK q hq n m z hz
  exact ⟨b, hb, s, le_onor K A hAK n m s.2, Slicing.coe_ne_zero_of_not_mem_prime A q hq hs,
    inv_mem_onor K A hAK q hq n m s hs, rfl⟩

theorem not_mem_of_ne_top_of_not_mem_prime (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) (hq : q.IsPrime) {r : ℕ}
    (n : Fin r → E) (m : ℕ) (M : Ideal (kummerNormalization K (localizationAt A q) n m)) (hM : M ≠ ⊤) (s : A) (hs : s ∉ q) :
    (⟨s, onor_le_onor_locAt K A q hq n m (le_onor K A hAK n m s.2)⟩ : kummerNormalization K (localizationAt A q) n m) ∉ M := by
  intro h
  apply hM
  refine M.eq_top_of_isUnit_mem h (Slicing.isUnit_of_inv_mem _ ?_ ?_)
  · exact Slicing.coe_ne_zero_of_not_mem_prime A q hq hs
  · exact inv_mem_onor K A hAK q hq n m s hs

theorem mem_maximal_of_mem_prime (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (q : Ideal A) (hq : q.IsPrime) {r : ℕ}
    (n : Fin r → E) (m : ℕ) (M : Ideal (kummerNormalization K (localizationAt A q) n m)) (hM : M.IsMaximal) (a : A) (ha : a ∈ q) :
    (⟨a, onor_le_onor_locAt K A q hq n m (le_onor K A hAK n m a.2)⟩ : kummerNormalization K (localizationAt A q) n m) ∈ M := by
  letI := (Subalgebra.inclusion (locAt_le_onor K A hAK q n m)).toRingHom.toAlgebra
  haveI := onor_isIntegral K (localizationAt A q) n m (locAt_le_onor K A hAK q n m)
  haveI := Slicing.isLocalRing_localizationAt A q hq
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := localizationAt A q) M
  have he := IsLocalRing.eq_maximalIdeal hmax
  have ha' : (⟨a, Slicing.le_localizationAt A q hq a.2⟩ : localizationAt A q) ∈ maximalIdeal (localizationAt A q) :=
    (Slicing.mem_maximalIdeal_localizationAt_iff hq _).2 ⟨a, 1, ha, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simp⟩
  rw [← he] at ha'
  exact ha'

end Onor

section Prime

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem exists_maximal_onor_locAt_of_prime (A : Subalgebra k E) (hAK : ∀ z ∈ A, z ∈ K) (p : Ideal A) (hp : p.IsPrime) {r : ℕ}
    (n : Fin r → E) (m : ℕ) (P : Ideal (kummerNormalization K A n m)) (hP : P.IsPrime)
    (hPp : ∀ a : A, (⟨a, le_onor K A hAK n m a.2⟩ : kummerNormalization K A n m) ∈ P ↔ a ∈ p) :
    ∃ M₀ : Ideal (kummerNormalization K (localizationAt A p) n m), M₀.IsMaximal ∧
      localizationAt (kummerNormalization K (localizationAt A p) n m) M₀ = localizationAt (kummerNormalization K A n m) P := by
  have hTP : kummerNormalization K (localizationAt A p) n m ≤ localizationAt (kummerNormalization K A n m) P := by
    intro z hz
    obtain ⟨b, hb, s, hs, rfl⟩ := exists_den_of_mem_onor_locAt K A hAK p hp n m z hz
    exact Algebra.subset_adjoin ⟨⟨b, hb⟩, ⟨s, le_onor K A hAK n m s.2⟩, fun h => hs ((hPp s).1 h), rfl⟩
  haveI := Slicing.isLocalRing_localizationAt (kummerNormalization K A n m) P hP
  let M₀ := (maximalIdeal (localizationAt (kummerNormalization K A n m) P)).comap (Subalgebra.inclusion hTP)
  haveI : M₀.IsPrime := Ideal.comap_isPrime _ _
  have hcomap : M₀.comap (Subalgebra.inclusion (onor_le_onor_locAt K A p hp n m)) = P := by
    ext b
    show (⟨(b : E), _⟩ : localizationAt (kummerNormalization K A n m) P) ∈ maximalIdeal _ ↔ b ∈ P
    rw [Slicing.mem_maximalIdeal_localizationAt_iff hP]
    constructor
    · rintro ⟨a, c, ha, hc, he⟩
      have hc0 : (c : E) ≠ 0 := Slicing.coe_ne_zero_of_not_mem_prime _ P hP hc
      have hbc : b * c = a := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul]
        change (b : E) = a / c at he
        rw [he]; field_simp
      have : b * c ∈ P := hbc ▸ ha
      rcases hP.mem_or_mem this with h | h
      · exact h
      · exact absurd h hc
    · intro hb
      exact ⟨b, 1, hb, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩
  refine ⟨M₀, ?_, ?_⟩
  · letI := (Subalgebra.inclusion (locAt_le_onor K A hAK p n m)).toRingHom.toAlgebra
    haveI := onor_isIntegral K (localizationAt A p) n m (locAt_le_onor K A hAK p n m)
    haveI := Slicing.isLocalRing_localizationAt A p hp
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := localizationAt A p) M₀ ?_
    have hle : maximalIdeal (localizationAt A p) ≤ M₀.comap (algebraMap (localizationAt A p) (kummerNormalization K (localizationAt A p) n m)) := by
      intro x hx
      obtain ⟨a, b, ha, hb, hx⟩ := (Slicing.mem_maximalIdeal_localizationAt_iff hp x).1 hx
      show (⟨(x : E), _⟩ : localizationAt (kummerNormalization K A n m) P) ∈ maximalIdeal _
      rw [Slicing.mem_maximalIdeal_localizationAt_iff hP]
      exact ⟨⟨a, le_onor K A hAK n m a.2⟩, ⟨b, le_onor K A hAK n m b.2⟩, (hPp a).2 ha,
        fun h => hb ((hPp b).1 h), hx⟩
    have hne : M₀.comap (algebraMap (localizationAt A p) (kummerNormalization K (localizationAt A p) n m)) ≠ ⊤ :=
      (Ideal.comap_isPrime _ M₀).ne_top
    change (Ideal.comap (algebraMap (localizationAt A p) (kummerNormalization K (localizationAt A p) n m)) M₀).IsMaximal
    rw [← (maximalIdeal.isMaximal (localizationAt A p)).eq_of_le hne hle]
    exact maximalIdeal.isMaximal _
  · rw [locAt_onor_locAt_eq K A hAK p hp n m M₀, hcomap]

theorem exists_common_denominator_mul_mem (A : Subalgebra k E) (p : Ideal A) (hp : p.IsPrime) {r : ℕ} (z : Fin r → E)
    (hz : ∀ i, z i ∈ localizationAt A p) : ∃ g : A, g ∉ p ∧ ∀ i, (g : E) * z i ∈ A := by
  classical
  choose a b hb he using fun i => (Slicing.mem_localizationAt_iff A p hp (z i)).1 (hz i)
  refine ⟨∏ i, b i, ?_, fun i => ?_⟩
  · have : (∏ i, b i) ∈ p.primeCompl := Submonoid.prod_mem _ fun i _ => hb i
    exact this
  · rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), he i]
    have hb0 : (b i : E) ≠ 0 := Slicing.coe_ne_zero_of_not_mem_prime A p hp (hb i)
    have : ((b i * ∏ j ∈ Finset.univ.erase i, b j : A) : E) * ((a i : E) / (b i : E)) =
        (((∏ j ∈ Finset.univ.erase i, b j) * a i : A) : E) := by
      push_cast
      field_simp
    rw [this]
    exact SetLike.coe_mem _

end Prime

end Foliation.AllRanks.Local.Uniformization
