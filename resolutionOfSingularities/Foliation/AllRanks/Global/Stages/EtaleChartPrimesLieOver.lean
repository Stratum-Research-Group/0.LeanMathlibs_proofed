import Foliation.AllRanks.Global.Stages.CoarseIdealStep

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep

universe u

section FF

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locE_mono_of_prime_trace {B B'' : Subalgebra k E} {Q : Ideal B} {Q'' : Ideal B''} (hBB : B ≤ B'')
    (hQQ : ∀ b : B, b ∉ Q → (⟨b, hBB b.2⟩ : B'') ∉ Q'') : locE B Q ≤ locE B'' Q'' := by
  unfold locE localizationAt
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B'' Q'' (hBB hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨⟨b, hBB b.2⟩, hQQ b hb, rfl⟩)

theorem mem_locE_of_mem_fracE_of_isEtaleOverAt [Desingularization.PerfectBaseField k] {B B'' : Subalgebra k E} {Q : Ideal B} {Q'' : Ideal B''} (hQ : Q.IsPrime)
    (hQ'' : Q''.IsPrime) (hBB : B ≤ B'') (hcap : idealSet Q'' ∩ (B : Set E) = idealSet Q)
    (het : IsEtaleOverAt B B'' (idealSet Q'')) {r : E} (hr : r ∈ fracE B) (hr'' : r ∈ locE B'' Q'') : r ∈ locE B Q := by
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k

  have hQQ : ∀ b : B, b ∉ Q → (⟨b, hBB b.2⟩ : B'') ∉ Q'' := by
    intro b hb hb''
    have : (b : E) ∈ idealSet Q := hcap ▸ ⟨⟨⟨b, hBB b.2⟩, hb'', rfl⟩, b.2⟩
    obtain ⟨q, hq, hqb⟩ := this
    exact hb (by rw [show b = q from Subtype.ext hqb.symm]; exact hq)
  have hQQ' : ∀ b : B, b ∈ Q → (⟨b, hBB b.2⟩ : B'') ∈ Q'' := by
    intro b hb
    have : (b : E) ∈ idealSet Q'' := (hcap.symm ▸ ⟨b, hb, rfl⟩ : (b : E) ∈ idealSet Q'' ∩ (B : Set E)).1
    obtain ⟨q, hq, hqb⟩ := this
    rw [show (⟨b, hBB b.2⟩ : B'') = q from Subtype.ext hqb.symm]; exact hq
  obtain ⟨-, g, hgB, hgQ, hBC, hEt⟩ := het
  set C := awayE B'' g with hCdef
  set Bq := locE B Q
  set Cq := locE B'' Q''
  have hg' : (⟨g, hgB⟩ : B'') ∉ Q'' := fun h => hgQ ⟨_, h, rfl⟩
  have hCCq : C ≤ Cq := by
    show awayE B'' g ≤ localizationAt B'' Q''
    unfold awayE
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B'' Q'' hx
    · rw [Set.mem_singleton_iff.1 hx]
      exact Algebra.subset_adjoin (Or.inr ⟨⟨g, hgB⟩, hg', rfl⟩)
  have hB''C : B'' ≤ C := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBq : B ≤ Bq := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q
  have hBqCq : Bq ≤ Cq := locE_mono_of_prime_trace hBB hQQ
  have hCqspec : Cq ∈ spec C := hBase.mid ⟨Q'', hQ'', rfl⟩ hB''C hCCq
  obtain ⟨P, hP, -, -, hlocC⟩ := hBase.atPrime hCCq hCqspec
  have hBqspec : Bq ∈ spec B := ⟨Q, hQ, rfl⟩
  obtain ⟨p, hp, hpiff, -, hlocB⟩ := hBase.atPrime hBq hBqspec
  have hpQ : p = Q := by
    ext a
    rw [hpiff a]
    constructor
    · intro h; by_contra ha; exact h (isUnitIn_localizationAt ha)
    · intro ha hU; exact (IntegralClosureProperties.mem_nonUnits_localization_of_mem hQ ha).2 hU
  subst hpQ
  letI iBC : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  letI iCCq : Algebra C Cq := (Subalgebra.inclusion hCCq).toRingHom.toAlgebra
  letI iBCq : Algebra B Cq := (Subalgebra.inclusion (hBq.trans hBqCq)).toRingHom.toAlgebra
  letI iBBq : Algebra B Bq := (Subalgebra.inclusion hBq).toRingHom.toAlgebra
  letI iBqCq : Algebra Bq Cq := (Subalgebra.inclusion hBqCq).toRingHom.toAlgebra
  have : IsScalarTower B C Cq := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : IsScalarTower B Bq Cq := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : Algebra.Etale B C := hEt
  have : Module.Flat B C := inferInstance
  have : IsLocalization.AtPrime Cq P := hlocC
  have : Module.Flat C Cq := IsLocalization.flat Cq P.primeCompl
  have : Module.Flat B Cq := Module.Flat.trans B C Cq
  have : IsLocalization.AtPrime Bq p := hlocB
  have : Module.Flat Bq Cq := (Module.flat_iff_of_isLocalization Bq p.primeCompl Cq).2 inferInstance
  have : IsLocalRing Bq := hBase.loc_iff.1 (Localizations.isLocalSubalgebra_localizationAt hp)
  have : IsLocalRing Cq := hBase.loc_iff.1 (Localizations.isLocalSubalgebra_localizationAt hQ'')
  have : IsLocalHom (algebraMap Bq Cq) := by
    refine ⟨fun x hx => ?_⟩
    have hxU : IsUnitIn Cq (x : E) := (hBase.isU_iff _).2 hx
    obtain ⟨a, b, hb, hxe⟩ := (mem_localizationAt_iff hp).1 x.2
    refine (hBase.isU_iff x).1 ?_
    by_cases ha : a ∈ p
    · exfalso
      have haN := IntegralClosureProperties.mem_nonUnits_localization_of_mem hQ'' (hQQ' a ha)
      have hbU := isUnitIn_localizationAt (hQQ b hb)
      obtain ⟨-, hx0, hxi⟩ := hxU
      obtain ⟨-, hb0, -⟩ := hbU
      apply haN.2
      refine ⟨haN.1, fun h0 => hx0 (by rw [hxe]; simp [show (a : E) = 0 from h0]), ?_⟩
      have e1 : ((a : E))⁻¹ = (x : E)⁻¹ * ((b : E))⁻¹ := by
        rw [hxe, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      rw [show ((⟨(a : E), hBB a.2⟩ : B'') : E) = (a : E) from rfl, e1]
      exact mul_mem hxi (Algebra.subset_adjoin (Or.inr ⟨⟨b, hBB b.2⟩, hQQ b hb, rfl⟩))
    · rw [hxe]; exact Localizations.isUnitIn_div_localizationAt hp ha hb
  have : Module.FaithfullyFlat Bq Cq := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨a, ha, b, hb, hb0, hre⟩ := hr
  let bq : Bq := ⟨b, hBq hb⟩
  let aq : Bq := ⟨a, hBq ha⟩
  have hmap : algebraMap Bq Cq aq ∈ (Ideal.span {bq}).map (algebraMap Bq Cq) := by
    have h1 : algebraMap Bq Cq aq = algebraMap Bq Cq bq * ⟨r, hr''⟩ := by
      apply Subtype.ext
      show a = b * r
      rw [hre, mul_div_cancel₀ _ hb0]
    rw [h1]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self bq))
  have hmem : aq ∈ Ideal.span {bq} := by
    have := Ideal.comap_map_eq_self_of_faithfullyFlat (A := Bq) (B := Cq) (Ideal.span {bq})
    rw [← this]
    exact hmap
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  have : r = (t : E) := by
    have ht' : (t : E) * b = a := congrArg Subtype.val ht
    rw [hre, ← ht', mul_div_cancel_right₀ _ hb0]
  rw [this]; exact t.2

theorem not_isUnitIn_localizationAt_div_of_mem_prime {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {x : E} {a b : A} (ha : a ∈ p) (hb : b ∉ p)
    (hx : x = a / b) : ¬ IsUnitIn (localizationAt A p) x := by
  rintro ⟨-, hx0, hxi⟩
  apply (IntegralClosureProperties.mem_nonUnits_localization_of_mem hp ha).2
  refine ⟨Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ _ a.2, fun h0 => hx0 (by rw [hx, h0, zero_div]), ?_⟩
  have e1 : ((a : E))⁻¹ = x⁻¹ * ((b : E))⁻¹ := by
    rw [hx, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ (coe_ne_zero_of_not_mem hb), mul_one]
  rw [e1]
  exact mul_mem hxi (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

end FF

theorem etaleChartPrimesLieOverPoints {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    EtaleChartPrimesLieOverPoints Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW B hB Q hQ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨-, hKB, hloc⟩ := hB
  obtain ⟨c0, σ, B'', Q'', hQ'', hBB, hσB, -, hcap, hetB, -⟩ := hloc Q hQ
  let Bc : Subalgebra k E := (sys.charts K).chart c0
  let τ : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have hτ : ∀ x : Bc, τ x ∈ B'' := fun x => hσB ⟨x, x.2, rfl⟩
  let ψ : Bc →+* B'' :=
    { toFun := fun x => ⟨τ x, hτ x⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hψ : ∀ x : Bc, ((ψ x : B'') : E) = τ x := fun x => rfl
  let Qc : Ideal Bc := Q''.comap ψ
  have hQc : Qc.IsPrime := Ideal.comap_isPrime ψ Q''
  obtain ⟨R, hR, hlo⟩ := hsys.2.1.1 c0 Qc hQc
  have hσK : ∀ x : K, τ (x : E) = (x : E) := fun x => σ.commutes x

  have hform : ∀ r ∈ R, ∃ a b : Bc, b ∉ Qc ∧ ((r : K) : E) = (a : E) / b ∧ ((r : K) : E) = τ a / τ b := by
    intro r hr
    obtain ⟨a, b, hb, hre⟩ := (mem_localizationAt_iff hQc).1 (hlo.1 ⟨r, hr, rfl⟩)
    refine ⟨a, b, hb, hre, ?_⟩
    rw [← hσK r, show ((r : K) : E) = (a : E) / b from hre, map_div₀]
  have hQQ : ∀ b : B, b ∉ Q → (⟨b, hBB b.2⟩ : B'') ∉ Q'' := by
    intro b hb hb''
    have : (b : E) ∈ idealSet Q := hcap ▸ ⟨⟨⟨b, hBB b.2⟩, hb'', rfl⟩, b.2⟩
    obtain ⟨q, hq, hqb⟩ := this
    exact hb (by rw [show b = q from Subtype.ext hqb.symm]; exact hq)
  have hdom1 : ∀ x ∈ Statement.mapToExtension K R, x ∈ locE B'' Q'' := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨a, b, hb, -, he⟩ := hform r hr
    exact (mem_localizationAt_iff hQ'').2 ⟨ψ a, ψ b, hb, he⟩
  have hdom2 : ∀ x ∈ nonUnits (Statement.mapToExtension K R), ¬ IsUnitIn (locE B'' Q'') x := by
    intro x hx hU
    have hxN := hlo.2 hx
    obtain ⟨⟨r, hr, rfl⟩, -⟩ := hx
    obtain ⟨a, b, hb, he1, he2⟩ := hform r hr
    have ha : a ∈ Qc := by
      by_contra ha
      apply hxN.2
      convert Localizations.isUnitIn_div_localizationAt hQc ha hb using 1
      all_goals first | rfl | exact he1
    exact not_isUnitIn_localizationAt_div_of_mem_prime hQ'' (a := ψ a) (b := ψ b) ha hb he2 hU
  have hsub : Statement.mapToExtension K R ≤ locE B Q := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_locE_of_mem_fracE_of_isEtaleOverAt hQ hQ'' hBB hcap hetB (hKB r) (hdom1 _ ⟨r, hr, rfl⟩)
  refine ⟨R, hR, hsub, fun x hx => ⟨hsub hx.1, fun hU => hdom2 x hx ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hU
  exact ⟨locE_mono_of_prime_trace hBB hQQ h1, h2, locE_mono_of_prime_trace hBB hQQ h3⟩

end Foliation.AllRanks.Global.Stages

end
