import Mathlib
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSets
universe u

section

section

section

variable {R₀ L : Type u} [CommRing R₀] [Field L] [Algebra R₀ L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_le {S T : Subalgebra R₀ L} (h : S ≤ T) {z : L} (hz : IsIntegral S z) : IsIntegral T z := by
  letI : Algebra S T := (Subalgebra.inclusion h).toAlgebra
  haveI : IsScalarTower S T L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hz.tower_top

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_trans_of_isIntegral (T T₁ : Subalgebra R₀ L) (hT : ∀ y ∈ T₁, IsIntegral T y) {z : L} (hz : IsIntegral T₁ z) :
    IsIntegral T z := by
  let f : T₁ →+* integralClosure T L :=
    (RingHom.id L).restrict T₁ (integralClosure T L) (fun x hx => hT x hx)
  have h2 : IsIntegral (integralClosure T L) z :=
    IsIntegral.map_of_comp_eq f (RingHom.id L) (by ext x; rfl) hz
  let C := integralClosure T L
  letI aRC : Algebra T C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  letI aRL : Algebra T L := T.toAlgebra
  letI : @IsScalarTower T C L aRC.toSMul aCL.toSMul aRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq T C L T.toCommSemiring C.toCommSemiring inferInstance
      aRC aCL aRL (fun _ => rfl)
  exact isIntegral_trans (R := T) (A := C) z h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.exists_mul_pow_mem_of_mem_adjoin_inv (S : Subalgebra R₀ L) {t : L} (ht : t ∈ S) (ht0 : t ≠ 0) {y : L}
    (hy : y ∈ Algebra.adjoin R₀ ((S : Set L) ∪ {t⁻¹})) : ∃ N : ℕ, y * t ^ N ∈ S := by
  refine Algebra.adjoin_induction (hx := hy) (fun x hx => ?_) (fun a => ⟨0, by simpa using S.algebraMap_mem a⟩)
    (fun x y _ _ hx hy => ?_) (fun x y _ _ hx hy => ?_)
  · rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨1, by rw [pow_one, inv_mul_cancel₀ ht0]; exact S.one_mem⟩
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : (x + y) * t ^ (N + M) = (x * t ^ N) * t ^ M + (y * t ^ M) * t ^ N := by ring
    rw [e]
    exact S.add_mem (S.mul_mem hN (S.pow_mem ht M)) (S.mul_mem hM (S.pow_mem ht N))
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : (x * y) * t ^ (N + M) = (x * t ^ N) * (y * t ^ M) := by ring
    rw [e]
    exact S.mul_mem hN hM

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.exists_pow_mul_isIntegral_of_adjoin_inv (S : Subalgebra R₀ L) {t : L} (ht : t ∈ S) (ht0 : t ≠ 0) {z : L}
    (hz : IsIntegral (Algebra.adjoin R₀ ((S : Set L) ∪ {t⁻¹})) z) : ∃ N : ℕ, IsIntegral S (t ^ N * z) := by
  set S₁ := Algebra.adjoin R₀ ((S : Set L) ∪ {t⁻¹}) with hS₁
  have hle : S ≤ S₁ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hs : t⁻¹ ∈ S₁ := Algebra.subset_adjoin (Or.inr rfl)
  letI : Algebra S S₁ := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower S S₁ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization (Submonoid.powers (⟨t, ht⟩ : S)) S₁ := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      have hy : (((y : S)) : L) = t ^ n := by rw [← hn, SubmonoidClass.coe_pow]
      refine IsUnit.of_mul_eq_one (⟨t⁻¹ ^ n, S₁.pow_mem hs n⟩ : S₁) (Subtype.ext ?_)
      change ((y : S) : L) * t⁻¹ ^ n = 1
      rw [hy, ← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    · obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.exists_mul_pow_mem_of_mem_adjoin_inv S ht ht0 z.2
      refine ⟨⟨⟨_, hN⟩, ⟨(⟨t, ht⟩ : S) ^ N, N, rfl⟩⟩, Subtype.ext ?_⟩
      change (z : L) * (((⟨t, ht⟩ : S) ^ N : S) : L) = (z : L) * t ^ N
      rw [SubmonoidClass.coe_pow]
    · have h2 := congrArg Subtype.val hxy
      have e : x = y := Subtype.ext h2
      rw [e]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨t, ht⟩ : S)) z hz
  obtain ⟨n, hn⟩ := m.2
  have hmt : (((m : S)) : L) = t ^ n := by rw [← hn, SubmonoidClass.coe_pow]
  have hm' : IsIntegral S (((m : S) : L) * z) := hm
  exact ⟨n, by rwa [hmt] at hm'⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mul_mem_of_map_eq_map {A B L : Type u} [CommRing A] [CommRing B] [CommRing L] [Algebra B L] (bA bB : A →+* B)
    {J : Ideal A} (hJ : J.map bA = J.map bB) {T : Set A} (hT : Ideal.span T = J) (M : Submodule B L) (w : L)
    (h : ∀ z ∈ T, algebraMap B L (bB z) * w ∈ M) : ∀ c ∈ J, algebraMap B L (bA c) * w ∈ M := by
  intro c hc
  have hm : bA c ∈ Ideal.span (bB '' T) := by
    rw [← Ideal.map_span, hT, ← hJ]; exact Ideal.mem_map_of_mem _ hc
  suffices H : ∀ y ∈ Ideal.span (bB '' T), algebraMap B L y * w ∈ M from H _ hm
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨z, hz, rfl⟩ := hx; exact h z hz
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact M.add_mem hx hy
  | smul d x _ hx =>
    rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
    exact M.smul_mem d hx

variable {A B K L : Type u} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra A K] [Algebra B L]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet (I : Ideal A) (c : A) : Set K := {z | ∃ y ∈ I, z = algebraMap A K y / algebraMap A K c}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSet (b₁ b₂ : A →+* B) (φ₁ φ₂ : K →+* L) (h₁ : ∀ a, φ₁ (algebraMap A K a) = algebraMap B L (b₁ a))
    (h₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B L (b₂ a)) {I : Ideal A} (hI : I.map b₁ = I.map b₂) (c' : A)
    {y : A} (hy : y ∈ I) :
    φ₁ (algebraMap A K y) / φ₂ (algebraMap A K c') ∈ Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet (K := K) I c') := by
  have H := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mul_mem_of_map_eq_map b₁ b₂ hI (T := (I : Set A)) (Ideal.span_eq I)
    (Subalgebra.toSubmodule (Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet (K := K) I c'))) (φ₂ (algebraMap A K c'))⁻¹
    (fun z hz => by
      rw [← h₂, ← div_eq_mul_inv, ← map_div₀]
      exact Algebra.subset_adjoin ⟨_, ⟨z, hz, rfl⟩, rfl⟩) y hy
  rw [div_eq_mul_inv, h₁]
  exact H

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (J : ι → Ideal A) (g : ι → A) : Set K := {z | ∃ i, z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet (K := K) (J i) (g i)}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct (φ₁ φ₂ : K →+* L) (g g' : ι → A) : L :=
  ∏ i, φ₁ (algebraMap A K (g i)) / φ₂ (algebraMap A K (g' i))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily (b₁ b₂ : A →+* B) (φ₁ φ₂ : K →+* L) (h₁ : ∀ a, φ₁ (algebraMap A K a) = algebraMap B L (b₁ a))
    (h₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B L (b₂ a)) (J : ι → Ideal A)
    (hJ : ∀ i, (J i).map b₁ = (J i).map b₂) (g' : ι → A) (i : ι) {y : A} (hy : y ∈ J i) :
    φ₁ (algebraMap A K y) / φ₂ (algebraMap A K (g' i)) ∈ Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g') :=
  Algebra.adjoin_mono (Set.image_mono (f := φ₂) (s := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet (K := K) (J i) (g' i)) (t := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g')
    (fun _ hz => ⟨i, hz⟩)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSet b₁ b₂ φ₁ φ₂ h₁ h₂ (hJ i) (g' i) hy)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_mem_adjoin (b₁ b₂ : A →+* B) (φ₁ φ₂ : K →+* L) (h₁ : ∀ a, φ₁ (algebraMap A K a) = algebraMap B L (b₁ a))
    (h₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B L (b₂ a)) (J : ι → Ideal A)
    (hJ : ∀ i, (J i).map b₁ = (J i).map b₂) (g g' : ι → A) (hg : ∀ i, g i ∈ J i) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g' ∈ Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g') :=
  Subalgebra.prod_mem _ fun i _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g' i (hg i)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_inv (φ₁ φ₂ : K →+* L) (g g' : ι → A) : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹ = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₂ φ₁ g' g := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => inv_div _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct_ne_zero (φ₁ φ₂ : K →+* L) (g g' : ι → A) (hg0 : ∀ i, algebraMap A K (g i) ≠ 0)
    (hg0' : ∀ i, algebraMap A K (g' i) ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g' ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero ((map_ne_zero φ₁).mpr (hg0 i)) ((map_ne_zero φ₂).mpr (hg0' i))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.inv_ratio_mem_adjoin_image_ratioSetFamily (b₁ b₂ : A →+* B) (φ₁ φ₂ : K →+* L) (h₁ : ∀ a, φ₁ (algebraMap A K a) = algebraMap B L (b₁ a))
    (h₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B L (b₂ a)) (J : ι → Ideal A)
    (hJ : ∀ i, (J i).map b₁ = (J i).map b₂) (g g' : ι → A) (hg : ∀ i, g i ∈ J i)
    (hg0 : ∀ i, algebraMap A K (g i) ≠ 0) (hg0' : ∀ i, algebraMap A K (g' i) ≠ 0) (i : ι) :
    φ₂ (algebraMap A K (g' i)) / φ₁ (algebraMap A K (g i)) ∈
      Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g' ∪ {(_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹}) := by
  set T := Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g' ∪ {(_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹})
  have hle : Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g') ≤ T := Algebra.adjoin_mono Set.subset_union_left
  have hρ : ∀ j, φ₁ (algebraMap A K (g j)) / φ₂ (algebraMap A K (g' j)) ≠ 0 := fun j =>
    div_ne_zero ((map_ne_zero φ₁).mpr (hg0 j)) ((map_ne_zero φ₂).mpr (hg0' j))
  have hP : ∏ j ∈ Finset.univ.erase i, φ₁ (algebraMap A K (g j)) / φ₂ (algebraMap A K (g' j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hρ j
  have e : φ₂ (algebraMap A K (g' i)) / φ₁ (algebraMap A K (g i)) = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹ *
      ∏ j ∈ Finset.univ.erase i, φ₁ (algebraMap A K (g j)) / φ₂ (algebraMap A K (g' j)) := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_inv, mul_assoc, inv_mul_cancel₀ hP,
      mul_one, inv_div]
  rw [e]
  exact T.mul_mem (Algebra.subset_adjoin (Or.inr rfl))
    (Subalgebra.prod_mem _ fun j _ => hle (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g' j (hg j)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.map_mem_adjoin_of_mem_ratioSetFamily (b₁ b₂ : A →+* B) (φ₁ φ₂ : K →+* L) (h₁ : ∀ a, φ₁ (algebraMap A K a) = algebraMap B L (b₁ a))
    (h₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B L (b₂ a)) (J : ι → Ideal A)
    (hJ : ∀ i, (J i).map b₁ = (J i).map b₂) (g g' : ι → A) (hg : ∀ i, g i ∈ J i)
    (hg0 : ∀ i, algebraMap A K (g i) ≠ 0) (hg0' : ∀ i, algebraMap A K (g' i) ≠ 0) {z : K}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g) :
    φ₁ z ∈ Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g' ∪ {(_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹}) := by
  obtain ⟨i, y, hy, rfl⟩ := hz
  set T := Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g' ∪ {(_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioProduct φ₁ φ₂ g g')⁻¹})
  have hle : Algebra.adjoin B (φ₂ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := K) J g') ≤ T := Algebra.adjoin_mono Set.subset_union_left
  have h2 : φ₂ (algebraMap A K (g' i)) ≠ 0 := (map_ne_zero φ₂).mpr (hg0' i)
  have e : φ₁ (algebraMap A K y / algebraMap A K (g i)) =
      (φ₁ (algebraMap A K y) / φ₂ (algebraMap A K (g' i))) *
        (φ₂ (algebraMap A K (g' i)) / φ₁ (algebraMap A K (g i))) := by
    rw [map_div₀, div_mul_div_cancel₀ h2]
  rw [e]
  exact T.mul_mem (hle (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratio_mem_adjoin_image_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g' i hy))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.inv_ratio_mem_adjoin_image_ratioSetFamily b₁ b₂ φ₁ φ₂ h₁ h₂ J hJ g g' hg hg0 hg0' i)

end

end

section

section

variable {R₁ R₂ L : Type u} [CommRing R₁] [CommRing R₂] [Field L] [Algebra R₁ L] [Algebra R₂ L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset (S : Subalgebra R₁ L) (S' : Subalgebra R₂ L) (h : ∀ x ∈ S, x ∈ S') {z : L}
    (hz : IsIntegral S z) : IsIntegral S' z :=
  IsIntegral.map_of_comp_eq ((RingHom.id L).restrict S S' h) (RingHom.id L) (by ext x; rfl) hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem (S : Subalgebra R₁ L) {z : L} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (A := L) (x := ⟨z, hz⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mem_adjoin_union_range_of_mem_adjoin {k : Type u} [Field k] [Algebra k L] (X : Set L) {x : L} (hx : x ∈ Algebra.adjoin R₁ X) :
    x ∈ Algebra.adjoin k (X ∪ Set.range (algebraMap R₁ L)) := by
  refine Algebra.adjoin_induction (hx := hx) (fun z hz => Algebra.subset_adjoin (Or.inl hz))
    (fun b => Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)) (fun x y _ _ hx hy => Subalgebra.add_mem _ hx hy)
    (fun x y _ _ hx hy => Subalgebra.mul_mem _ hx hy)

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSets
