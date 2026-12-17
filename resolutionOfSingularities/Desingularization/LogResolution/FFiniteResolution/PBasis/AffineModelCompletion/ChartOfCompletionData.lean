import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisCardinality
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.UnitTimesMonomial
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.RegularChartInCompletion
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.MonomialDenominator
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.DeterminantUnitTimesMonomial
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials

universe u

variable (p : ℕ) [Fact p.Prime]

theorem existsChartOfCompletionData_of_residueLift (hK2 : IsPBasisRegularParamsAppendResidueLift.{u} p) : ExistsChartOfCompletionData.{u} p := by
  intro Ω _ _ _ w hcw κ₁ L₁ hk hL1 hth S r c e x y W hr hxV hxP hSreg hdim hspan hle hmax hWres hb hSCl hRes
    A hAfg hAfr hAle Ψ h0Ψ A₀ hA₀ hAA₀ hA₀S hden hdens ζ hζS hζ1 hζx x₀ y₀ W₀ hx₀A hy₀A hW₀A hx₀ hy₀ hW₀
    N τ hτ hτA j hjA hj0 hjmono hjτ h hhS hhmono hhτ hΨ
  classical
  haveI : CharP S p := RingHom.charP (S.val : S →+* Ω) Subtype.val_injective p
  let x0S : Fin r → S := fun i => ⟨x₀ i, hA₀S (hx₀A i)⟩
  let y0S : Fin c → S := fun i => ⟨y₀ i, hA₀S (hy₀A i)⟩
  let W0S : Fin e → S := fun l => ⟨W₀ l, hA₀S (hW₀A l)⟩
  obtain ⟨hspan0, hres0, hpb0⟩ :=
    regularParams_isPBasis_of_approx_sq hK2 w S x y W hdim hspan hmax hWres hb ζ hζS hζ1 x0S y0S W0S hx₀ hy₀ hW₀
  set t0 : Fin (r + c + e) → S := Fin.append (Fin.append x0S y0S) W0S with ht0def
  have ht0A : ∀ i, ((t0 i : S) : Ω) ∈ A₀ := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [ht0def, Fin.append_left]; exact hx₀A i
      · simp only [ht0def, Fin.append_left, Fin.append_right]; exact hy₀A j
    · simp only [ht0def, Fin.append_right]; exact hW₀A l
  have hx0 : ∀ i, ((x i : S) : Ω) ≠ 0 := fun i h => (hxP i).ne_zero (Subtype.ext h)
  have hunit : ∀ s : S, w (s : Ω) = 1 → IsUnit s := by
    intro s hs
    by_contra hnu
    have hm : s ∈ maximalIdeal S := (mem_maximalIdeal _).2 hnu
    rw [hmax, hs] at hm
    exact lt_irrefl _ hm
  obtain ⟨g, hgS, hg1, a, hga⟩ := hhmono
  have hg0 : g ≠ 0 := fun h => by rw [h, map_zero] at hg1; exact zero_ne_one hg1
  have h0 : h ≠ 0 := by
    rw [hga]
    exact mul_ne_zero hg0 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i))
  have hN : r + c + e = N :=
    card_eq_of_isPBasis_of_subset_valuationClosure w hcw L₁ hL1 hth S hSCl t0 hpb0 τ hτ (fun i => hA₀S (hτA i)) h hhS h0 hhτ
  subst hN
  have hA₀L : ∀ f ∈ A₀, f ∈ L₁ := fun f hf => IsAffineModel.le_toSubalgebra hA₀ hf
  let tL : Fin (r + c + e) → L₁ := fun i => ⟨((t0 i : S) : Ω), hA₀L _ (ht0A i)⟩
  have htb : ∀ f ∈ S, ∃! a : (Fin (r + c + e) → Fin p) → Ω, (∀ I, a I ∈ S) ∧
      f = ∑ I, pMonomial p (fun i => ((tL i : L₁) : Ω)) I * a I ^ p := by
    intro f hf
    obtain ⟨z, hz, -⟩ := hpb0 ⟨f, hf⟩
    refine ⟨fun I => (z I : Ω), ⟨fun I => (z I).2, ?_⟩, fun b hb' => ?_⟩
    · have := congrArg Subtype.val hz
      simpa [pMonomial, tL] using this
    · apply eq_of_sum_pMonomial_mul_pow_eq S t0 hpb0 _ _ hb'.1 (fun I => (z I).2)
      have := congrArg Subtype.val hz
      have e1 : f = ∑ I, pMonomial p (fun i => ((t0 i : S) : Ω)) I * ((z I : S) : Ω) ^ p := by
        simpa [pMonomial] using this
      exact hb'.2.symm.trans e1
  have hCmono : ∀ C : Matrix (Fin (r + c + e) → Fin p) (Fin (r + c + e) → Fin p) Ω, (∀ I J, C I J ∈ S) →
      (∀ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I = ∑ J, pMonomial p (fun i => ((tL i : L₁) : Ω)) J * C I J ^ p) →
      IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) C.det := by
    intro C hCS hC
    let τS : Fin (r + c + e) → S := fun i => ⟨τ i, hA₀S (hτA i)⟩
    let hS' : S := ⟨h, hhS⟩
    have hmonS : ∃ g' : S, IsUnit g' ∧ ∃ a' : Fin r → ℕ, hS' = g' * ∏ i, x i ^ a' i :=
      ⟨⟨g, hgS⟩, hunit _ hg1, a, Subtype.ext (by simp [hS', hga])⟩
    have hhS' : ∀ a0 : S, ∃ cc : (Fin (r + c + e) → Fin p) → S, hS' ^ p * a0 = ∑ I, pMonomial p τS I * cc I ^ p := by
      intro a0
      obtain ⟨c', hc'S, hc'⟩ := hhτ (a0 : Ω) a0.2
      refine ⟨fun I => ⟨c' I, hc'S I⟩, Subtype.ext ?_⟩
      simpa [pMonomial, τS, hS'] using hc'
    let CS : Matrix (Fin (r + c + e) → Fin p) (Fin (r + c + e) → Fin p) S := Matrix.of fun I J => ⟨C I J, hCS I J⟩
    have hCS' : ∀ I, pMonomial p τS I = ∑ J, pMonomial p t0 J * CS I J ^ p := by
      intro I
      apply Subtype.ext
      simpa [pMonomial, τS, CS, tL] using hC I
    obtain ⟨g', hg'u, a', hdet⟩ := detIsUnitMulMonomial p S x t0 τS hS' hxP hpb0 hmonS hhS' CS hCS'
    have hdetC : C.det = ((CS.det : S) : Ω) := by
      have : C = (S.val.toRingHom).mapMatrix CS := by ext I J; rfl
      rw [this, ← RingHom.map_det]; rfl
    refine ⟨(g' : Ω), g'.2, fun h' => hg'u.ne_zero (Subtype.ext h'), ?_, fun i => (a' i : ℤ), ?_⟩
    · obtain ⟨u, hu⟩ := hg'u
      have h1 : ((g' : S) : Ω) * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
        rw [← hu]; exact congrArg Subtype.val u.mul_inv
      rw [← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : Sˣ) : S).2
    · rw [hdetC, hdet]
      simp [zpow_natCast]
  obtain ⟨β, hβA, hβ0, hβmono, hβ⟩ := existsMonomialDenominator p Ω w hcw κ₁ L₁ hk hL1 hth S tL τ (fun i => ((x i : S) : Ω))
    (fun i => ⟨hA₀S (ht0A i), hA₀S (hτA i)⟩) (fun i => (x i).2) hx0 hτ htb A₀ hA₀ hA₀S
    (fun i => ⟨ht0A i, hτA i⟩) j hjA hj0 hjmono hjτ hCmono
  have hpi : IsPIndependent p (residue S ∘ W0S) := by
    intro a0 ha0 I
    obtain ⟨z, -, hz⟩ := hres0 0
    have e1 := hz a0 ha0.symm
    have e2 := hz 0 (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    rw [e1, ← e2]; rfl
  obtain ⟨A', hA'fg, hA₀A', hA'S, hA'β, R, hRc, hRS, hRreg, hRdim, hRmax, hRspan, hRLS⟩ :=
    existsRegularChartInCompletion p Ω w κ₁ hk S (Fin.append x0S y0S) W0S hSreg hdim hspan0 hle hmax hpi hpb0 A₀ hA₀.1
      (fun f hf => hA₀S hf) ht0A hdens β hβA hβ0 hβ
  subst hr
  have hA₀R : ∀ f ∈ A₀, f ∈ R := fun f hf => by
    rw [← SetLike.mem_coe, hRc]
    exact ⟨f, hA₀A' hf, 1, A'.one_mem, by simp, by simp⟩
  have hRctr : R = centerSubalgebra w A' := SetLike.coe_injective (hRc.trans (coe_centerSubalgebra A').symm)
  have hA'L : ∀ f ∈ A', f ∈ L₁ := fun f hf => by
    obtain ⟨n, hn⟩ := hA'β f hf
    have hβL := hA₀L β hβA
    have : f = (β ^ n * f) / β ^ n := by field_simp
    rw [this]
    exact L₁.div_mem (hA₀L _ hn) (pow_mem hβL n)
  have hRL : ∀ f : Ω, f ∈ R ↔ f ∈ L₁ ∧ f ∈ S := by
    intro f
    rw [hRLS]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(IntermediateField.adjoin_le_iff.2 (fun a ha => hA'L a ha)) h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      obtain ⟨g', hg', h'', hh'', rfl⟩ := (hA₀.2.2 f).1 h1
      exact div_mem (IntermediateField.subset_adjoin _ _ (hA₀A' hg'))
        (IntermediateField.subset_adjoin _ _ (hA₀A' hh''))
  have hRK : R ≤ L₁.toSubalgebra := fun f hf => ((hRL f).1 hf).1
  set RL : Subalgebra κ₁ L₁ := R.comap L₁.val with hRLdef
  have hmapR : RL.map L₁.val = R := map_comap_val hRK
  have hRLmap : ∀ f : Ω, f ∈ RL.map L₁.val ↔ f ∈ L₁ ∧ f ∈ S := by rw [hmapR]; exact hRL
  let eR : RL ≃ₐ[κ₁] R :=
    (Subalgebra.equivMapOfInjective RL L₁.val val_injective).trans (Subalgebra.equivOfEq _ _ hmapR)
  have hSunit : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S := by
    intro s hs hs1
    obtain ⟨u, hu⟩ := hunit ⟨s, hs⟩ hs1
    have h1 : s * (((u⁻¹ : Sˣ) : S) : Ω) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rw [hu] at this; exact this
    rw [← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : Sˣ) : S).2
  have hSle : ∀ s ∈ S, w s ≤ 1 := fun s hs => hle ⟨s, hs⟩
  have he : ∀ i, ∃ ε ∈ S, w ε = 1 ∧ x₀ i = ((x i : S) : Ω) * ε := by
    intro i
    obtain ⟨z, hzS, hz⟩ := hx₀ i
    refine ⟨1 + ζ * (ζ / ((x i : S) : Ω)) * z, S.add_mem S.one_mem (S.mul_mem (S.mul_mem hζS (hζx i)) hzS),
      ?_, ?_⟩
    · apply Valuation.map_one_add_of_lt
      rw [map_mul, map_mul]
      calc w ζ * w (ζ / ((x i : S) : Ω)) * w z ≤ w ζ * 1 * 1 := by
            gcongr
            · exact hSle _ (hζx i)
            · exact hSle _ hzS
        _ < 1 := by simpa using hζ1
    · rw [hz]; field_simp [hx0 i]
  let x' : Fin (Desingularization.rationalRank (Desingularization.restrict w L₁)) → RL := fun i =>
    ⟨⟨x₀ i, hA₀L _ (hx₀A i)⟩, show x₀ i ∈ R from hA₀R _ (hx₀A i)⟩
  let y' : Fin c → RL := fun i => ⟨⟨y₀ i, hA₀L _ (hy₀A i)⟩, show y₀ i ∈ R from hA₀R _ (hy₀A i)⟩
  have hRle1 : ∀ f : RL, Desingularization.restrict w L₁ f ≤ 1 := fun f => hSle _ (hRS f.2)
  have hdensR : ∀ s : S, ∃ f : RL, w ((s : Ω) - ((f : L₁) : Ω)) < 1 := by
    intro s
    obtain ⟨a0, ha0, hsa⟩ := hdens s
    have haR : a0 ∈ R := by
      rw [← SetLike.mem_coe, hRc]
      obtain ⟨g', hg', h'', hh'', h1, rfl⟩ := ha0
      exact ⟨g', hA₀A' hg', h'', hA₀A' hh'', h1, rfl⟩
    exact ⟨⟨⟨a0, ((hRL a0).1 haR).1⟩, haR⟩, hsa⟩
  obtain ⟨W'', hW''⟩ := hRes RL hRle1 hdensR
  have hreg : IsRegularLocalRing RL := IsRegularLocalRing.of_ringEquiv eR.toRingEquiv.symm
  have hEss : Algebra.EssFiniteType κ₁ RL := by
    refine (Algebra.EssFiniteType.iff_of_algEquiv eR).2 ?_
    rw [hRctr]; exact essFiniteType_centerSubalgebra hA'fg
  have hfr : IsFractionRing RL L₁ := isFractionRing_of_forall_eq_div fun f => by
    by_cases hf0 : f = 0
    · exact ⟨0, RL.zero_mem, 1, RL.one_mem, one_ne_zero, by simp [hf0]⟩
    · obtain ⟨g', hg', h'', hh'', hfe⟩ := (hA₀.2.2 (f : Ω)).1 f.2
      have hh0 : h'' ≠ 0 := fun h0 => hf0 (Subtype.ext (by rw [hfe, h0, div_zero]; rfl))
      refine ⟨⟨g', hA₀L _ hg'⟩, hA₀R _ hg', ⟨h'', hA₀L _ hh''⟩, hA₀R _ hh'',
        fun e0 => hh0 (congrArg Subtype.val e0), Subtype.ext ?_⟩
      simpa using hfe
  have hmaxRL : ∀ f : RL, f ∈ maximalIdeal RL ↔ Desingularization.restrict w L₁ f < 1 := by
    intro f
    have := hRmax (eR.toRingEquiv f)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] at this
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact this
  have hxR : ∀ i, ((Fin.append x0S y0S i : S) : Ω) = (((Fin.append x' y' i : RL) : L₁) : Ω) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; rfl
    · simp only [Fin.append_right]; rfl
  have hsymm : ∀ z : R, (((eR.symm z : RL) : L₁) : Ω) = (z : Ω) := fun z => by
    have := congrArg (fun q : R => (q : Ω)) (eR.apply_symm_apply z)
    exact this
  have hspanRL : Ideal.span (Set.range (Fin.append x' y')) = maximalIdeal RL := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmaxRL _).2 ?_
      have hm : (Fin.append x0S y0S i) ∈ maximalIdeal S := hspan0 ▸ Ideal.subset_span ⟨i, rfl⟩
      rw [hmax, hxR i] at hm
      exact hm
    · intro f hf
      have hfR : eR.toRingEquiv f ∈ maximalIdeal R := (hRmax _).2 ((hmaxRL f).1 hf)
      obtain ⟨cc, hcc⟩ := (hRspan _).1 hfR
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => eR.symm (cc i), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [smul_eq_mul]
      push_cast
      have e1 : (((f : RL) : L₁) : Ω) = ((eR.toRingEquiv f : R) : Ω) := rfl
      rw [e1, hcc]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsymm, hxR i]
  have hdimRL : ringKrullDim RL = ((Desingularization.rationalRank (Desingularization.restrict w L₁) + c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eR.toRingEquiv]; exact hRdim
  have hRM : Desingularization.IsRegularLocalModel (Desingularization.restrict w L₁) RL (Fin.append x' y') :=
    ⟨hreg, hEss, hfr, hRle1, hmaxRL, hspanRL, hdimRL⟩
  have hxI : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L₁) (fun i => (x' i : L₁)) := by
    choose ε hεS hε1 hxε using he
    have hε0 : ∀ i, ε i ≠ 0 := fun i h0 => by
      have h1 := hε1 i; rw [h0, map_zero] at h1; exact zero_ne_one h1
    refine ⟨fun i h0 => ?_, fun a0 ha0 => hxV.2 a0 ?_⟩
    · have h1 : x₀ i = 0 := congrArg Subtype.val h0
      rw [hxε i] at h1
      exact mul_ne_zero (hx0 i) (hε0 i) h1
    · rw [← ha0]
      apply Finset.prod_congr rfl
      intro i _
      show w _ ^ _ = w (x₀ i) ^ _
      rw [hxε i, map_mul, hε1 i, mul_one]
  have hAR : A ≤ RL := fun f hf => hA₀R _ (hAA₀ (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩))
  have hmono : ∀ b0 : L₁, IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) (b0 : Ω) → Desingularization.IsUnitTimesMonomial RL x' b0 :=
    fun b0 hb0 => isUnitTimesMonomial_of_isUnitMulLaurentMonomial S RL (fun i => ((x i : S) : Ω)) x' hx0 hSunit hSle hRLmap he b0 hb0
  have key1 : ∀ g0 ∈ A', ∃ b ∈ A.map L₁.val, b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) b ∧
      g0 * b ∈ A.map L₁.val := by
    intro g0 hg0
    obtain ⟨n, hn⟩ := hA'β g0 hg0
    obtain ⟨b₁, hb₁A, hb₁0, hb₁M, hb₁⟩ := hden _ hn
    obtain ⟨b₂, hb₂A, hb₂0, hb₂M, hb₂⟩ := hden β hβA
    refine ⟨(β * b₂) ^ n * b₁, (A.map L₁.val).mul_mem ((A.map L₁.val).pow_mem hb₂ n) hb₁A,
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero hβ0 hb₂0)) hb₁0,
      isUnitMulLaurentMonomial_mul S _ hx0 (isUnitMulLaurentMonomial_pow S _ hx0 (isUnitMulLaurentMonomial_mul S _ hx0 hβmono hb₂M) n) hb₁M, ?_⟩
    have e1 : g0 * ((β * b₂) ^ n * b₁) = (β ^ n * g0 * b₁) * b₂ ^ n := by ring
    rw [e1]
    exact (A.map L₁.val).mul_mem hb₁ ((A.map L₁.val).pow_mem hb₂A n)
  have keyF : ∀ u : Finset Ω, (∀ g0 ∈ u, g0 ∈ A') → ∃ b ∈ A.map L₁.val, b ≠ 0 ∧
      IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) b ∧ ∀ g0 ∈ u, g0 * b ∈ A.map L₁.val := by
    intro u
    refine Finset.induction_on u (fun _ => ⟨1, one_mem _, one_ne_zero, isUnitMulLaurentMonomial_one S _, by simp⟩) ?_
    intro g0 u _ ih hmem
    obtain ⟨b₁, hb₁A, hb₁0, hb₁M, hb₁⟩ := ih fun g' h' => hmem g' (Finset.mem_insert_of_mem h')
    obtain ⟨b₂, hb₂A, hb₂0, hb₂M, hb₂⟩ := key1 g0 (hmem g0 (Finset.mem_insert_self _ _))
    refine ⟨b₁ * b₂, mul_mem hb₁A hb₂A, mul_ne_zero hb₁0 hb₂0, isUnitMulLaurentMonomial_mul S _ hx0 hb₁M hb₂M,
      fun g' hg' => ?_⟩
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · rw [show g' * (b₁ * b₂) = g' * b₂ * b₁ by ring]; exact mul_mem hb₂ hb₁A
    · rw [show g' * (b₁ * b₂) = g' * b₁ * b₂ by ring]; exact mul_mem (hb₁ g' hg') hb₂A
  obtain ⟨tA, htA⟩ := hA'fg
  have htR : ∀ g0 ∈ tA, g0 ∈ A' := fun g0 hg0 => htA ▸ Algebra.subset_adjoin hg0
  obtain ⟨b, hbA, hb0, hbM, htb'⟩ := keyF tA htR
  obtain ⟨b', hb', rfl⟩ := Subalgebra.mem_map.1 hbA
  have hb0' : ((b' : L₁) : Ω) ≠ 0 := hb0
  let sD : Finset L₁ := (tA.image (· * ((b' : L₁) : Ω))).subtype (· ∈ L₁)
  have hsD : ∀ a ∈ sD, a ∈ A := by
    intro a ha
    rw [Finset.mem_subtype] at ha
    obtain ⟨g0, hg0, hga⟩ := Finset.mem_image.1 ha
    have : ((a : L₁) : Ω) ∈ A.map L₁.val := hga ▸ htb' g0 hg0
    exact coe_mem_map_val_iff.1 this
  set B : Subalgebra κ₁ L₁ := A ⊔ Algebra.adjoin κ₁ ((fun a => a / b') '' (sD : Set L₁)) with hB
  have hBmap : B.map L₁.val ≤ R := by
    refine Subalgebra.map_le.2 (sup_le (fun f hf => hAR hf) (Algebra.adjoin_le ?_))
    rintro _ ⟨a, ha, rfl⟩
    change (((a / b' : L₁)) : Ω) ∈ R
    rw [Finset.mem_coe, Finset.mem_subtype] at ha
    obtain ⟨g0, hg0, hga⟩ := Finset.mem_image.1 ha
    rw [IntermediateField.coe_div, ← hga, mul_div_cancel_right₀ _ hb0']
    rw [← SetLike.mem_coe, hRc]
    exact ⟨g0, htR g0 hg0, 1, A'.one_mem, by simp, by simp⟩
  have hA'le : A' ≤ B.map L₁.val := by
    rw [← htA]
    refine Algebra.adjoin_le fun g0 hg0 => ?_
    have hgK : g0 ∈ L₁ := hA'L g0 (htR g0 hg0)
    have hgbK : g0 * ((b' : L₁) : Ω) ∈ L₁ := L₁.mul_mem hgK b'.2
    have ha : (⟨g0 * ((b' : L₁) : Ω), hgbK⟩ : L₁) ∈ sD :=
      Finset.mem_subtype.2 (Finset.mem_image_of_mem _ hg0)
    have e1 : (((⟨g0 * ((b' : L₁) : Ω), hgbK⟩ : L₁) / b' : L₁) : Ω) = g0 := by
      rw [IntermediateField.coe_div]
      exact mul_div_cancel_right₀ _ hb0'
    rw [← e1]
    exact coe_mem_map_val_iff.2 ((le_sup_right : Algebra.adjoin κ₁ _ ≤ B) (Algebra.subset_adjoin ⟨_, ha, rfl⟩))
  have hctrB : centerSubalgebra w (B.map L₁.val) = R := by
    rw [hRctr]
    apply le_antisymm
    · exact centerSubalgebra_le_of_le_centerSubalgebra (hBmap.trans hRctr.le)
    · exact centerSubalgebra_mono hA'le
  refine ⟨RL, x', ⟨⟨c, y', hRM⟩, hxI, W'', hW''⟩, hAR,
    ⟨sD, b', hsD, hb', hmono b' hbM, fun f hf => hRle1 ⟨f, hBmap (coe_mem_map_val_iff.2 hf)⟩, fun f => ?_⟩,
    fun ψ hψ => ⟨hmono ψ (hΨ ψ hψ).1, fun h1 => hA₀R _ ((hΨ ψ hψ).2 h1)⟩⟩
  rw [exists_div_iff_mem_centerSubalgebra_map, hctrB]
  exact Iff.rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
