import Desingularization.WeakFactorization.QuotientPullback.RegularParameters.LocalizedPolynomialParameters
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.RegularityOfProduct
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientPullback.SncTransfer
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine IsLocalRing

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem map_mem_span_image (i : K →ₐ[k] L) {P : Subalgebra k K} {R' : Subalgebra k L} (hPR : P.map i ≤ R')
    {T : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn P T) : i x ∈ _root_.Desingularization.LogRegularModels.spanIn R' (i '' T) := by
  have hx' : x ∈ Submodule.span P T := hx
  clear hx
  show i x ∈ Submodule.span R' (i '' T)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul p y _ hy =>
      have hp : i p ∈ R' := hPR (Subalgebra.mem_map.2 ⟨p, p.2, rfl⟩)
      have he : i (p • y) = (⟨i p, hp⟩ : R') • i y := by
        simp [Subalgebra.smul_def, map_mul]
      rw [he]; exact Submodule.smul_mem _ _ hy

theorem span_subset_of_subset {E : Type u} [Field E] [Algebra k E] {R : Subalgebra k E} {T : Set E}
    (hT : T ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R T ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R T := hx
  clear hx
  show x ∈ R
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy

theorem span_image_span_eq (i : K →ₐ[k] L) {P : Subalgebra k K} {R' : Subalgebra k L} (hPR : P.map i ≤ R')
    (T : Set K) : _root_.Desingularization.LogRegularModels.spanIn R' (i '' _root_.Desingularization.LogRegularModels.spanIn P T) = _root_.Desingularization.LogRegularModels.spanIn R' (i '' T) := by
  apply Set.Subset.antisymm
  · intro y hy
    have hy' : y ∈ Submodule.span R' (i '' _root_.Desingularization.LogRegularModels.spanIn P T) := hy
    show y ∈ Submodule.span R' (i '' T)
    refine (Submodule.span_le.2 ?_) hy'
    rintro _ ⟨x, hx, rfl⟩
    exact map_mem_span_image i hPR hx
  · intro y hy
    have hy' : y ∈ Submodule.span R' (i '' T) := hy
    show y ∈ Submodule.span R' (i '' _root_.Desingularization.LogRegularModels.spanIn P T)
    exact Submodule.span_mono (Set.image_mono (fun z hz => Submodule.subset_span hz)) hy'

theorem radical_span_eq {E : Type u} [Field E] [Algebra k E] (R : Subalgebra k E) (S : Set E) :
    _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.radical R S := by
  have h : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
    show ((Submodule.span R (Submodule.span R S : Set E) : Set E)) = (Submodule.span R S : Set E)
    rw [Submodule.span_eq]
  unfold _root_.Desingularization.LogRegularModels.radical
  rw [h]

private theorem spanIn_eq_image_span {E : Type u} [Field E] [Algebra k E] (R : Subalgebra k E) {S : Set E}
    (hS : S ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R S =
      (Subtype.val : R → E) '' (Ideal.span ((Subtype.val : R → E) ⁻¹' S) : Set R) := by
  have hS' : S = (Algebra.linearMap R E) '' ((Subtype.val : R → E) ⁻¹' S) := by
    ext x; constructor
    · intro hx; exact ⟨⟨x, hS hx⟩, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  show ((Submodule.span R S : Set E)) = _
  conv_lhs => rw [hS']
  rw [Submodule.span_image, Submodule.map_coe]
  rfl

private theorem radical_eq_image {E : Type u} [Field E] [Algebra k E] (R : Subalgebra k E) {S : Set E}
    (hS : S ⊆ R) :
    _root_.Desingularization.LogRegularModels.radical R S =
      (Subtype.val : R → E) '' ((Ideal.span ((Subtype.val : R → E) ⁻¹' S)).radical : Set R) := by
  ext f
  unfold _root_.Desingularization.LogRegularModels.radical
  rw [spanIn_eq_image_span R hS]
  constructor
  · rintro ⟨hf, n, y, hy, hyf⟩
    refine ⟨⟨f, hf⟩, ⟨n, ?_⟩, rfl⟩
    have hye : y = ⟨f, hf⟩ ^ n := Subtype.ext (by simpa using hyf)
    rw [← hye]; exact hy
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hx
    exact ⟨x.2, n, x ^ n, hn, by simp⟩

private theorem mem_radical_span_of_mem_radical (i : K →ₐ[k] L) {P : Subalgebra k K} {R' : Subalgebra k L}
    (hPR : P.map i ≤ R') {S : Set K} (hS : S ⊆ P) {a : K}
    (ha : a ∈ _root_.Desingularization.LogRegularModels.radical P S) (x : R') (hx : (x : L) = i a) :
    x ∈ (Ideal.span ((Subtype.val : R' → L) ⁻¹' (i '' S))).radical := by
  obtain ⟨-, n, hn⟩ := ha
  have h1 := map_mem_span_image i hPR hn
  have hSR : i '' S ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩; exact hPR (Subalgebra.mem_map.2 ⟨t, hS ht, rfl⟩)
  rw [spanIn_eq_image_span R' hSR] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  refine ⟨n, ?_⟩
  have hye : y = x ^ n := Subtype.ext (by simp [hyx, hx, map_pow])
  rw [← hye]; exact hy

theorem radical_image_eq_of_radical_eq (i : K →ₐ[k] L) {P : Subalgebra k K} {R' : Subalgebra k L} (hPR : P.map i ≤ R')
    {T : Set K} (hT : T ⊆ P) {g : K} (hg : g ∈ P) (hrad : _root_.Desingularization.LogRegularModels.radical P T = _root_.Desingularization.LogRegularModels.radical P {g}) :
    _root_.Desingularization.LogRegularModels.radical R' (i '' T) = _root_.Desingularization.LogRegularModels.radical R' {i g} := by
  have hTR : i '' T ⊆ R' := by
    rintro _ ⟨t, ht, rfl⟩; exact hPR (Subalgebra.mem_map.2 ⟨t, hT ht, rfl⟩)
  have hgR : ({i g} : Set L) ⊆ R' := by
    rintro _ rfl; exact hPR (Subalgebra.mem_map.2 ⟨g, hg, rfl⟩)
  have hgT : g ∈ _root_.Desingularization.LogRegularModels.radical P T := by
    rw [hrad]; exact ⟨hg, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton g)⟩
  have h1 : (Ideal.span ((Subtype.val : R' → L) ⁻¹' (i '' T))).radical ≤
      (Ideal.span ((Subtype.val : R' → L) ⁻¹' {i g})).radical := by
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hx
    have htg : t ∈ _root_.Desingularization.LogRegularModels.radical P {g} := by
      rw [← hrad]; exact ⟨hT ht, 1, by rw [pow_one]; exact Submodule.subset_span ht⟩
    have hm := mem_radical_span_of_mem_radical i hPR (Set.singleton_subset_iff.2 hg) htg x hxt.symm
    rwa [Set.image_singleton] at hm
  have h2 : (Ideal.span ((Subtype.val : R' → L) ⁻¹' {i g})).radical ≤
      (Ideal.span ((Subtype.val : R' → L) ⁻¹' (i '' T))).radical := by
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro x hx
    exact mem_radical_span_of_mem_radical i hPR hT hgT x hx
  rw [radical_eq_image R' hTR, radical_eq_image R' hgR, le_antisymm h1 h2]

private theorem span_image_eq_maximalIdeal_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (ψ : A ≃+* B) {s : Set A}
    (hs : Ideal.span s = IsLocalRing.maximalIdeal A) :
    Ideal.span (ψ '' s) = IsLocalRing.maximalIdeal B := by
  rw [← Ideal.map_span, hs]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    intro hu
    apply ha
    have h := hu.map ψ.symm
    rwa [RingEquiv.symm_apply_apply] at h
  · intro x hx
    have hx' : ψ.symm x ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      intro hu
      apply hx
      have h := hu.map ψ
      rwa [RingEquiv.apply_symm_apply] at h
    have h := Ideal.mem_map_of_mem ψ hx'
    rwa [RingEquiv.apply_symm_apply] at h

private theorem map_primeCompl_comap_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (q : Ideal B) [q.IsPrime] [(q.comap (e : A →+* B)).IsPrime] :
    Submonoid.map e.toMonoidHom (q.comap (e : A →+* B)).primeCompl = q.primeCompl := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    intro h'
    apply hx
    have h'' := Ideal.mem_comap.1 h'
    rwa [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h''

private theorem exists_params_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (ψ : A ≃+* B) {m n : ℕ} (f : Fin m → A) (y : Fin n → A)
    (hs : Ideal.span (Set.range f ∪ Set.range y) = IsLocalRing.maximalIdeal A)
    (hd : ringKrullDim A = ↑(m + n)) :
    ∃ z' : Fin (m + n) → B, Ideal.span (Set.range z') = IsLocalRing.maximalIdeal B ∧
      ringKrullDim B = ↑(m + n) ∧ ∀ j, z' (Fin.castAdd n j) = ψ (f j) := by
  refine ⟨fun x => ψ (Fin.append f y x), ?_, ?_, fun j => by simp⟩
  · have hr : Set.range (fun x => ψ (Fin.append f y x)) = ψ '' (Set.range f ∪ Set.range y) := by
      rw [← _root_.Desingularization.WeakFactorization.QuotientPullback.RegularParameters.range_fin_append,
        ← Set.range_comp]
      rfl
    rw [hr]
    exact span_image_eq_maximalIdeal_of_ringEquiv ψ hs
  · rw [← ringKrullDim_eq_of_ringEquiv ψ, hd]

private theorem exists_params_localization_transfer {R S T : Type*} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [CommRing T] [IsLocalRing T] [Algebra S T] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) (hdim : ringKrullDim R = m)
    (e : Polynomial R ≃+* S) (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime T q]
    (hpC : Ideal.comap Polynomial.C (q.comap (e : Polynomial R →+* S)) = IsLocalRing.maximalIdeal R) :
    ∃ n, ∃ z' : Fin (m + n) → T, Ideal.span (Set.range z') = IsLocalRing.maximalIdeal T ∧
      ringKrullDim T = ↑(m + n) ∧ ∀ j, z' (Fin.castAdd n j) = algebraMap S T (e (Polynomial.C (z j))) := by
  haveI : (q.comap (e : Polynomial R →+* S)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨n, y, hy, hdimL⟩ :=
    _root_.Desingularization.WeakFactorization.QuotientPullback.RegularParameters.exists_regular_parameters_localization_polynomial
      z hz hdim (q.comap (e : Polynomial R →+* S)) hpC
  have H := map_primeCompl_comap_of_ringEquiv e q
  obtain ⟨z', h1, h2, h3⟩ := exists_params_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap (e : Polynomial R →+* S))) T e H) _ y hy hdimL
  refine ⟨n, z', h1, h2, fun j => ?_⟩
  rw [h3, IsLocalization.ringEquivOfRingEquiv_eq]

private theorem exists_params_of_over (i : K →ₐ[k] L) {P : Subalgebra k K} [IsRegularLocalRing P]
    {m : ℕ} (z : Fin m → P) (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal P)
    (hdim : ringKrullDim P = m) {v : L} (hv : Transcendental i.fieldRange v) {R' : Subalgebra k L}
    (h : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P v)) (ho : LiesOver i R' P) [IsLocalRing R'] :
    ∃ n, ∃ z' : Fin (m + n) → R', Ideal.span (Set.range z') = IsLocalRing.maximalIdeal R' ∧
      ringKrullDim R' = ↑(m + n) ∧ ∀ j, (z' (Fin.castAdd n j) : L) = i (z j) := by
  classical
  have spp := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hAR : adjoinElement i P v ≤ R' := by
    obtain ⟨q0, -, hq0⟩ := h
    rw [hq0]; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra (adjoinElement i P v) R' := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  obtain ⟨q, hq, hmem, -, hloc⟩ := spp.atPrime hAR h
  let e := polynomialEquiv i P hv
  let p : Ideal (Polynomial P) := q.comap (e : Polynomial P →+* adjoinElement i P v)
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  have hpC : Ideal.comap Polynomial.C p = IsLocalRing.maximalIdeal P := by
    ext a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← spp.isU_iff a,
      ← isUnitIn_map_iff_of_over i ho a.2, ← polynomialEquiv_C i P hv a, ← hmem]
    rfl
  haveI := hloc
  obtain ⟨n, z', h1, h2, h3⟩ := exists_params_localization_transfer (T := R') z hz hdim e q hpC
  refine ⟨n, z', h1, h2, fun j => ?_⟩
  rw [h3]
  exact polynomialEquiv_C i P hv (z j)

theorem snc_of_chart_over_point [Desingularization.PerfectBaseField k] (i : K →ₐ[k] L) {P : Subalgebra k K} (hP : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint P) {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π P) (hπP : π P ⊆ P) {v : L} (hv : Transcendental i.fieldRange v) {R' : Subalgebra k L}
    (h : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P v)) (ho : LiesOver i R' P) (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R') {π' : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hπ' : _root_.Desingularization.LogRegularModels.spanIn R' (π' R') = _root_.Desingularization.LogRegularModels.spanIn R' (i '' π P)) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R' := by
  classical
  have spp := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have dfp := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k
  haveI : IsLocalRing P := by
    obtain ⟨A0, -, hA0⟩ := hP
    exact spp.loc_iff.1 (spp.spec_iff.1 hA0).1
  obtain ⟨hreg, m, z, S, hz, hdim, hrad⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc
      spp dfp π P hP hs
  haveI := hreg
  haveI : IsRegularLocalRing R' := isRegularLocalRing_of_over i hv h ho
  obtain ⟨n, z', hz', hdim', hz'i⟩ := exists_params_of_over i z hz hdim hv h ho
  have hg : ((∏ j ∈ S, z j : P) : K) ∈ P := (∏ j ∈ S, z j).2
  have hrad' : _root_.Desingularization.LogRegularModels.radical R' (π' R') = _root_.Desingularization.LogRegularModels.radical R' {i ((∏ j ∈ S, z j : P) : K)} := by
    rw [← radical_span_eq R' (π' R'), hπ', radical_span_eq, radical_image_eq_of_radical_eq i ho.1 hπP hg hrad]
  have hprod : ((∏ x ∈ S.map (Fin.castAddEmb n), z' x : R') : L) = i ((∏ j ∈ S, z j : P) : K) := by
    rw [Finset.prod_map]
    push_cast
    rw [map_prod]
    exact Finset.prod_congr rfl (fun j _ => hz'i j)
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.snc_of_span_eq_maximalIdeal
    spp dfp π' R' hR' z' (S.map (Fin.castAddEmb n)) hz' hdim' (by rw [hrad', hprod])

end
end Desingularization.WeakFactorization.QuotientPullback.SncTransfer
