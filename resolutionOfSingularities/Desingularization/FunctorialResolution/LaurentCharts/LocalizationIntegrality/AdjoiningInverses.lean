import Desingularization.FunctorialResolution.LaurentCharts.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
universe u

section

variable {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin (B : Subalgebra k L) {t s : L} (ht : t ∈ B) (hts : t * s = 1) {y : L}
    (hy : y ∈ Algebra.adjoin k ((B : Set L) ∪ {s})) : ∃ N : ℕ, y * t ^ N ∈ B := by
  refine Algebra.adjoin_induction (hx := hy) (fun x hx => ?_)
    (fun a => ⟨0, by simpa using B.algebraMap_mem a⟩)
    (fun x y _ _ hx hy => ?_) (fun x y _ _ hx hy => ?_)
  · rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨1, by rw [pow_one, mul_comm, hts]; exact B.one_mem⟩
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : (x + y) * t ^ (N + M) = (x * t ^ N) * t ^ M + (y * t ^ M) * t ^ N := by ring
    rw [e]
    exact B.add_mem (B.mul_mem hN (B.pow_mem ht M)) (B.mul_mem hM (B.pow_mem ht N))
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : (x * y) * t ^ (N + M) = (x * t ^ N) * (y * t ^ M) := by ring
    rw [e]
    exact B.mul_mem hN hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isIntegral_of_le {S T : Subalgebra k L} (h : S ≤ T) {z : L} (hz : IsIntegral S z) :
    IsIntegral T z := by
  letI : Algebra S T := (Subalgebra.inclusion h).toAlgebra
  haveI : IsScalarTower S T L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hz.tower_top

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_adjoin_of_isIntegral (B : Subalgebra k L) (hB : ∀ z : L, IsIntegral B z → z ∈ B) {t s : L} (ht : t ∈ B)
    (hts : t * s = 1) (z : L) (hz : IsIntegral (Algebra.adjoin k ((B : Set L) ∪ {s})) z) :
    z ∈ Algebra.adjoin k ((B : Set L) ∪ {s}) := by
  set B₁ := Algebra.adjoin k ((B : Set L) ∪ {s}) with hB₁
  have hle : B ≤ B₁ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hs : s ∈ B₁ := Algebra.subset_adjoin (Or.inr rfl)
  letI : Algebra B B₁ := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower B B₁ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization (Submonoid.powers (⟨t, ht⟩ : B)) B₁ := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      have hy : (((y : B)) : L) = t ^ n := by rw [← hn, SubmonoidClass.coe_pow]
      refine IsUnit.of_mul_eq_one (⟨s ^ n, B₁.pow_mem hs n⟩ : B₁) (Subtype.ext ?_)
      change ((y : B) : L) * s ^ n = 1
      rw [hy, ← mul_pow, hts, one_pow]
    · obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.exists_mul_pow_mem_of_mem_adjoin B ht hts z.2
      refine ⟨⟨⟨_, hN⟩, ⟨(⟨t, ht⟩ : B) ^ N, N, rfl⟩⟩, Subtype.ext ?_⟩
      change (z : L) * (((⟨t, ht⟩ : B) ^ N : B) : L) = (z : L) * t ^ N
      rw [SubmonoidClass.coe_pow]
    · have h2 := congrArg Subtype.val hxy
      have e : x = y := Subtype.ext h2
      rw [e]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨t, ht⟩ : B)) z hz
  obtain ⟨n, hn⟩ := m.2
  have hmt : (((m : B)) : L) = t ^ n := by rw [← hn, SubmonoidClass.coe_pow]
  have hm' : IsIntegral B (((m : B) : L) * z) := hm
  have h1 : ((m : B) : L) * z ∈ B := hB _ hm'
  have e : z = (((m : B) : L) * z) * s ^ n := by
    rw [hmt, mul_comm (t ^ n) z, mul_assoc, ← mul_pow, hts, one_pow, mul_one]
  rw [e]
  exact B₁.mul_mem (hle h1) (B₁.pow_mem hs n)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.adjoin_union_eq_adjoin_inv (B B' : Subalgebra k L) (hB : ∀ z : L, IsIntegral B z → z ∈ B) {t s : L} (ht : t ∈ B)
    (hts : t * s = 1) (hs : s ∈ Algebra.adjoin k ((B : Set L) ∪ B')) (S : Subalgebra k L)
    (hS : S ≤ Algebra.adjoin k ((B : Set L) ∪ {s})) (hB' : ∀ z ∈ B', IsIntegral S z) :
    Algebra.adjoin k ((B : Set L) ∪ B') = Algebra.adjoin k ((B : Set L) ∪ {s}) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_adjoin_of_isIntegral B hB ht hts z (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isIntegral_of_le hS (hB' z hz))
  · rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · rw [Set.mem_singleton_iff.mp hz]
      exact hs

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_integralClosure_of_isIntegral (S : Subalgebra k L) (z : L)
    (hz : IsIntegral ((integralClosure S L).restrictScalars k) z) :
    z ∈ (integralClosure S L).restrictScalars k := by
  have hz' : IsIntegral (integralClosure S L) z := hz
  let C := integralClosure S L
  letI aRC : Algebra S C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  letI aRL : Algebra S L := S.toAlgebra
  letI : @IsScalarTower S C L aRC.toSMul aCL.toSMul aRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq S C L S.toCommSemiring C.toCommSemiring inferInstance
      aRC aCL aRL (fun _ => rfl)
  exact isIntegral_trans (R := S) (A := C) z hz'

end

end Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
