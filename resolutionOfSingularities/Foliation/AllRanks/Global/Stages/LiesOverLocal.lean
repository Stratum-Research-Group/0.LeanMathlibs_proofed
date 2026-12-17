import Foliation.AllRanks.Global.Stages.NormalizationFiniteType

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

section E

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fracE_mono_of_le {B C : Subalgebra k E} (h : B ≤ C) {x : E} (hx : x ∈ fracE B) : x ∈ fracE C := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem fracE_div {C : Subalgebra k E} {x g : E} (hx : x ∈ fracE C) (hg : g ∈ C) (hg0 : g ≠ 0) :
    x / g ∈ fracE C := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact ⟨a, ha, b * g, C.mul_mem hb hg, mul_ne_zero hb0 hg0, by rw [div_div]⟩

theorem fracE_of_locE {C : Subalgebra k E} (Q : Ideal C) (hQ : Q.IsPrime) {x : E} (hx : x ∈ fracE (locE C Q)) :
    x ∈ fracE C := by
  obtain ⟨y, hy, z, hz, hz0, rfl⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE C Q hQ hy
  obtain ⟨a', b', hb', rfl⟩ := exists_eq_div_of_mem_locE C Q hQ hz
  have hb0 : (b : E) ≠ 0 := fun h => hb (by
    rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero C).symm)]; exact Q.zero_mem)
  have hb0' : (b' : E) ≠ 0 := fun h => hb' (by
    rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero C).symm)]; exact Q.zero_mem)
  have ha0' : (a' : E) ≠ 0 := fun h => hz0 (by rw [h, zero_div])
  refine ⟨(a : E) * b', C.mul_mem a.2 b'.2, (b : E) * a', C.mul_mem b.2 a'.2, mul_ne_zero hb0 ha0', ?_⟩
  field_simp

theorem ice_locE_of_ice {C : Subalgebra k E} (hC : IsIntClosedInFracE C) (Q : Ideal C) (hQ : Q.IsPrime) : IsIntClosedInFracE (locE C Q) := by
  intro x hx hi
  obtain ⟨p, hp, hpchar, -, hloc⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).atPrime (le_locE_self C Q) ⟨Q, hQ, rfl⟩
  letI : Algebra C (locE C Q) := (Subalgebra.inclusion (le_locE_self C Q)).toRingHom.toAlgebra
  haveI := hloc
  haveI : IsScalarTower C (locE C Q) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, hm⟩, hmi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hi
  have hsm : ((⟨m, hm⟩ : p.primeCompl) • x) = (m : E) * x := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [hsm] at hmi
  have hmU : IsUnitIn (locE C Q) (m : E) := by
    by_contra h
    exact hm ((hpchar m).2 h)
  have hfr : (m : E) * x ∈ fracE C := by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := fracE_of_locE Q hQ hx
    exact ⟨m * a, C.mul_mem m.2 ha, b, hb, hb0, by rw [mul_div_assoc]⟩
  have h1 : (m : E) * x ∈ C := hC _ hfr hmi
  have e1 : x = (m : E)⁻¹ * ((m : E) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hmU.2.1, one_mul]
  rw [e1]
  exact Subalgebra.mul_mem _ hmU.2.2 (le_locE_self C Q h1)

theorem not_mem_spanIn_of_div_nonUnits {O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra O) {I : Set E} {g : E} (hg0 : g ≠ 0)
    (hg : g ∈ spanIn O I) (hI : ∀ f ∈ I, f / g ∈ nonUnits O) : False := by
  have hN := (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).nonU_add hO
  have key : ∀ z ∈ Submodule.span O I, z / g ∈ spanIn O (nonUnits O) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem f hf => exact Submodule.subset_span (hI f hf)
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      have e1 : (t • x) / g = t • (x / g) := by rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc]
      rw [e1]; exact Submodule.smul_mem _ t hx
  have h1 := key g hg
  rw [div_self hg0, hN] at h1
  exact h1.2 ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩

theorem spanIn_subset_of_le' {R T : Subalgebra k E} (hRT : R ≤ T) {S : Set E} : spanIn R S ⊆ spanIn T S := by
  intro z hz
  have hz' : z ∈ Submodule.span R S := hz
  show z ∈ Submodule.span T S
  clear hz
  induction hz' using Submodule.span_induction with
  | mem f hf => exact Submodule.subset_span hf
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have e1 : r • a = (⟨r, hRT r.2⟩ : T) • a := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]; exact Submodule.smul_mem _ _ ha

theorem pow_span_subset_spanIn_pow {R T : Subalgebra k E} (hRT : R ≤ T) {S : Set E} {h : E} (hS : S ⊆ spanIn T {h}) :
    ∀ m : ℕ, ∀ z ∈ ((Submodule.span R S) ^ m : Submodule R E), z ∈ spanIn T {h ^ m} := by
  intro m
  induction m with
  | zero =>
    intro z hz
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨y, rfl⟩ := hz
    rw [pow_zero]
    show _ ∈ Submodule.span T {(1 : E)}
    exact Submodule.mem_span_singleton.2 ⟨⟨y, hRT y.2⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩
  | succ m ih =>
    intro z hz
    rw [pow_succ] at hz
    show z ∈ Submodule.span T {h ^ (m + 1)}
    refine Submodule.mul_induction_on (C := fun z => z ∈ Submodule.span T {h ^ (m + 1)}) hz ?_ ?_
    · intro x hx y hy
      have hy' : y ∈ Submodule.span T {h} := Submodule.span_le.2 hS (spanIn_subset_of_le' hRT hy)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ Submodule.span T {h ^ m} from ih x hx)
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy'
      refine Submodule.mem_span_singleton.2 ⟨a * b, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, pow_succ, map_mul]
      ring
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy

end E

section K

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem dominates_toE_of_restrictK {T : Subalgebra k E} {R : Subalgebra k K} (h : Dominates (restrictK K T) R) :
    Dominates T (Statement.mapToExtension K R) := by
  refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact h.1 hy, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hyU⟩
  refine ⟨h.1 hy, ?_⟩
  intro hU
  have hyN : y ∈ nonUnits R := by
    refine ⟨hy, fun hU' => hyU ⟨⟨y, hy, rfl⟩, hU.2.1, ⟨y⁻¹, hU'.2.2, map_inv₀ K.val y⟩⟩⟩
  apply (h.2 hyN).2
  refine ⟨h.1 hy, fun h0 => hU.2.1 (by rw [h0]; rfl), ?_⟩
  show K.val y⁻¹ ∈ T
  rw [map_inv₀]; exact hU.2.2

set_option maxHeartbeats 1600000 in
theorem liesOverPoint_local [IsAlgClosed k] [CharZero k] {Yi : Model k K} {c : IdealSheaf k K} {N' : ℕ}
    (hYv : Yi.Nonempty → IsNormalVariety Yi) (hcI : IsCoherentIdeal Yi c)
    (O B C : Subalgebra k E) (JO J : Set E) (ph s g : E)
    (hB : B = awayE O g) (hKB : ∀ a : K, (a : E) ∈ fracE B) (hJB : J ⊆ B) (hJ : J = spanIn B JO)
    (hph : ph ∈ J) (hph0 : ph ≠ 0) (hC : C = rootChart B J ph s)
    (hB1 : ∀ p : Ideal O, p.IsPrime → ∃ R ∈ Yi, LiesOverPoint K O p R)
    (hLIC : ∀ p : Ideal O, p.IsPrime → ∀ R ∈ Yi, LiesOverPoint K O p R →
      (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE O p)
        (((Submodule.span (locE O p) JO) ^ N' : Submodule (locE O p) E) : Set E)) ∧
      (∀ F ∈ JO, F ^ N' ∈ integralClosureIdeal (locE O p) ((fun f : K => (f : E)) '' c R)))
    (Q : Ideal C) (hQ : Q.IsPrime) : ∃ R ∈ normalizedBlowup Yi c, LiesOverPoint K C Q R := by
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hmemC : ∀ x, x ∈ C ↔ x ∈ rootChart B J ph s := fun x => by rw [hC]
  have hOB : O ≤ B := hB ▸ subalgebra_le_awayE O g
  have hBC : B ≤ C := fun x hx => (hmemC x).2
    ⟨isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl hx)), IntermediateField.subset_adjoin k _ (Or.inl hx)⟩
  have hdivC : ∀ f ∈ J, f / ph ∈ C := fun f hf => (hmemC _).2
    ⟨isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)),
     IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ (Or.inl (hJB hf)))
      (IntermediateField.subset_adjoin k _ (Or.inl (hJB hph)))⟩
  have hOC : O ≤ C := hOB.trans hBC
  have hJOJ : JO ⊆ J := by rw [hJ]; exact subset_spanIn_self _ _
  have hp : (Q.comap (Subalgebra.inclusion hOC)).IsPrime := Ideal.comap_isPrime _ Q
  have hdomCO := locE_dominates_locE_comap hOC Q hQ
  have hTloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (locE C Q) := (hBase.spec_iff.1 ⟨Q, hQ, rfl⟩).1
  have hCice : IsIntClosedInFracE C := by rw [hC]; exact isIntClosedInFracE_rootChart B J ph s
  have hTice : IsIntClosedInFracE (locE C Q) := ice_locE_of_ice hCice Q hQ
  have hKC : ∀ a : K, (a : E) ∈ fracE C := fun a => fracE_mono_of_le hBC (hKB a)
  have hKT : ∀ a : K, (a : E) ∈ fracE (locE C Q) := fun a => fracE_mono_of_le (le_locE_self C Q) (hKC a)
  obtain ⟨R1, hR1, hlo1⟩ := hB1 _ hp
  have hdS'R1 : Dominates (restrictK K (locE C Q)) R1 := dominates_restrictK K (dominates_trans_subalgebraE hdomCO hlo1)
  obtain ⟨hLi, hLii⟩ := hLIC _ hp R1 hR1 hlo1
  have hOpT : locE O (Q.comap (Subalgebra.inclusion hOC)) ≤ locE C Q := hdomCO.1
  have hJOph : JO ⊆ spanIn (locE C Q) {ph} := by
    intro F hF
    show F ∈ Submodule.span (locE C Q) {ph}
    refine Submodule.mem_span_singleton.2 ⟨⟨F / ph, le_locE_self C Q (hdivC F (hJOJ hF))⟩, ?_⟩
    rw [Algebra.smul_def]
    show F / ph * ph = F
    rw [div_mul_cancel₀ _ hph0]
  have hphspan : ph ∈ spanIn (locE C Q) JO := by
    have h1 : ph ∈ spanIn B JO := by rw [← hJ]; exact hph
    exact spanIn_subset_of_le' (hBC.trans (le_locE_self C Q)) h1
  obtain ⟨F0, hF0, hF0U⟩ : ∃ F0 ∈ JO, IsUnitIn (locE C Q) (F0 / ph) := by
    by_contra hno
    push Not at hno
    exact not_mem_spanIn_of_div_nonUnits hTloc hph0 hphspan
      (fun F hF => ⟨le_locE_self C Q (hdivC F (hJOJ hF)), hno F hF⟩)
  have hF00 : F0 ≠ 0 := fun h0 => hF0U.2.1 (by rw [h0, zero_div])
  have hF0N0 : F0 ^ N' ≠ 0 := pow_ne_zero _ hF00
  have hphN0 : ph ^ N' ≠ 0 := pow_ne_zero _ hph0
  have hf_div : ∀ f ∈ c R1, (f : E) / ph ^ N' ∈ locE C Q := by
    intro f hf
    have h1 : (f : E) ∈ integralClosureIdeal (locE C Q) {ph ^ N'} :=
      hIcl.mono hOpT (fun z hz => hIcl.span.2.2.1 (pow_span_subset_spanIn_pow hOpT hJOph N' z hz)) (hLi f hf)
    have h2 : IsIntegral (locE C Q) ((f : E) / ph ^ N') := by
      refine hBase.normal_val.2 (fun O' hO' hTO => ?_)
      have h3 := (hIcl.val.1 h1) O' hO' hTO
      obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 (show (f : E) ∈ Submodule.span O' {ph ^ N'} from h3)
      rw [← ho, Algebra.smul_def]
      show (o : E) * ph ^ N' / ph ^ N' ∈ O'
      rw [mul_div_assoc, div_self hphN0, mul_one]
      exact o.2
    exact hTice _ (fracE_div (hKT f) (le_locE_self C Q (C.pow_mem (hBC (hJB hph)) N')) hphN0) h2
  have hg' : F0 ^ N' ∈ integralClosureIdeal (locE C Q) ((fun f : K => (f : E)) '' c R1) :=
    hIcl.mono hOpT (fun z hz => hIcl.span.2.2.1 (Submodule.subset_span hz)) (hLii F0 hF0)
  have hratio : ∀ f ∈ c R1, (f : E) / F0 ^ N' ∈ locE C Q := by
    intro f hf
    have e1 : (f : E) / F0 ^ N' = (f : E) / ph ^ N' * ((F0 / ph)⁻¹) ^ N' := by
      rw [inv_div, div_pow]; field_simp
    rw [e1]
    exact Subalgebra.mul_mem _ (hf_div f hf) (Subalgebra.pow_mem _ hF0U.2.2 N')
  obtain ⟨f0, hf0, hf0U⟩ : ∃ f0 ∈ c R1, IsUnitIn (locE C Q) ((f0 : E) / F0 ^ N') := by
    by_contra hno
    push Not at hno
    obtain ⟨O', hO'v, hO'd⟩ := hBase.val_ex hTloc
    exact not_mem_spanIn_of_div_nonUnits (hBase.val hO'v).1 hF0N0 ((hIcl.val.1 hg') O' hO'v hO'd.1) (by
      rintro _ ⟨f, hf, rfl⟩
      exact hO'd.2 ⟨hratio f hf, hno f hf⟩)
  have hf00 : (f0 : E) ≠ 0 := fun h0 => hf0U.2.1 (by rw [h0, zero_div])
  have hprinc : spanIn (restrictK K (locE C Q)) (c R1) = spanIn (restrictK K (locE C Q)) {f0} := by
    show (Submodule.span (restrictK K (locE C Q)) (c R1) : Set K) = Submodule.span (restrictK K (locE C Q)) {f0}
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 (fun f hf => ?_)
      have hmem : f / f0 ∈ restrictK K (locE C Q) := by
        show K.val (f / f0) ∈ locE C Q
        rw [map_div₀]
        have e1 : K.val f / K.val f0 = (f : E) / F0 ^ N' * ((f0 : E) / F0 ^ N')⁻¹ := by
          show (f : E) / (f0 : E) = _
          rw [inv_div]; field_simp
        rw [e1]
        exact Subalgebra.mul_mem _ (hratio f hf) hf0U.2.2
      refine Submodule.mem_span_singleton.2 ⟨⟨f / f0, hmem⟩, ?_⟩
      rw [Algebra.smul_def]
      show f / f0 * f0 = f
      have hf0' : f0 ≠ 0 := fun h0 => hf00 (by rw [h0]; rfl)
      rw [div_mul_cancel₀ _ hf0']
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span hf0))
  have hS'n : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (restrictK K (locE C Q)) := by
    intro x hx
    let φ : restrictK K (locE C Q) →+* locE C Q :=
      { toFun := fun y => ⟨K.val (y : K), y.2⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }
    have h1 : IsIntegral (locE C Q) (K.val x) :=
      IsIntegral.map_of_comp_eq φ (K.val : K →+* E) (RingHom.ext fun _ => rfl) hx
    exact hTice _ (hKT x) h1
  obtain ⟨R', hR', hd⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).up (hYv ⟨R1, hR1⟩) hcI hR1 (isLocalSubalgebra_restrictK K hTloc) hS'n hdS'R1
    ⟨f0, hprinc⟩
  exact ⟨R', hR', dominates_toE_of_restrictK K hd⟩

end K

end Foliation.AllRanks.Global.Stages

end
