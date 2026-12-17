import Foliation.AllRanks.Local.Uniformization.NormalisationLocalisation
import Foliation.AllRanks.Local.Uniformization.RegularLocusSpreads

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts Uniformization

set_option linter.style.haveILetI false

theorem weakVGSpreads_of_regularBoundarySpreads_of_ggAtSpreads (hR : RegularBoundarySpreads.{u}) (hG : GGAtSpreads.{u}) : WeakVGSpreads.{u} := by
  intro k E _ _ _ _ K hE hAlg F hinv A hfg hic hAK hfrac p hp r m G n hVG
  classical
  obtain ⟨⟨hm, hGp, hnG, hW⟩, hGG⟩ := hVG
  obtain ⟨g, hgp, hgG⟩ := exists_common_denominator_mul_mem A p hp G hGp
  have g0 : (g : E) ≠ 0 := Slicing.coe_ne_zero_of_not_mem_prime A p hp hgp
  have hAB : A ≤ kummerNormalization K A n m := le_onor K A hAK n m
  letI : Algebra A (kummerNormalization K A n m) := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI hint : Algebra.IsIntegral A (kummerNormalization K A n m) := onor_isIntegral K A n m hAB
  haveI := hic
  haveI := hp
  haveI hftA : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hGK : ∀ i, G i ∈ K := fun i => locAt_subset_field K A hAK p _ (hGp i)
  have hnK : ∀ i, IsIntegral K (n i) := fun i => by
    refine IsIntegral.of_pow hm ?_
    rw [hnG i]
    exact isIntegral_algebraMap (R := K) (A := E) (x := (⟨G i, hGK i⟩ : K))
  haveI hfin : Module.Finite A (kummerNormalization K A n m) :=
    Assembly.onor_moduleFinite K A (fun z hz => hAK z hz) hfrac n m hm hnK hAB
  haveI : IsScalarTower k A (kummerNormalization K A n m) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBfg : (kummerNormalization K A n m).FG := by
    have : Algebra.FiniteType A (kummerNormalization K A n m) := inferInstance
    exact (Subalgebra.fg_iff_finiteType _).2 (Algebra.FiniteType.trans (R := k) (S := A) hftA this)
  have hfracB : ∀ z ∈ K, ∃ a ∈ kummerNormalization K A n m, ∃ b ∈ kummerNormalization K A n m, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac z hz
    exact ⟨a, hAB ha, b, hAB hb, hb0, rfl⟩

  have hx : ∀ i, (g : E) * n i ∈ kummerNormalization K A n m := fun i => by
    refine ⟨?_, (kummerExtension K n m).mul_mem (mem_kprime_of_mem K n m (hAK g g.2)) (n_mem_kprime K n m i)⟩
    show IsIntegral A ((g : E) * n i)
    refine IsIntegral.of_pow hm ?_
    have : ((g : E) * n i) ^ m = ((g ^ (m - 1) * ⟨(g : E) * G i, hgG i⟩ : A) : E) := by
      rw [mul_pow, hnG i]
      push_cast
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    rw [this]
    exact isIntegral_algebraMap (R := A) (A := E) (x := g ^ (m - 1) * ⟨(g : E) * G i, hgG i⟩)
  let x : Fin r → kummerNormalization K A n m := fun i => ⟨(g : E) * n i, hx i⟩

  have hclaim : ∀ P : Ideal (kummerNormalization K A n m), P.IsPrime → P.LiesOver p → ∃ h : A, h ∉ p ∧
      ∀ Q : Ideal (kummerNormalization K A n m), Q.IsPrime → P ≤ Q → algebraMap A (kummerNormalization K A n m) h ∉ Q →
        ∃ _ : IsRegularLocalRing (localizationAt (kummerNormalization K A n m) Q), ∃ x'' : Fin r → localizationAt (kummerNormalization K A n m) Q,
          IsImageFamily x x'' ∧ CodimOne.Local.Statement.IsPartOfRegularSystem x'' ∧ IsFreeStronglyGoodAt K F (localizationAt (kummerNormalization K A n m) Q) x'' := by
    intro P hP hlo
    have hPc : P.comap (algebraMap A (kummerNormalization K A n m)) = p := (Ideal.over_def P p).symm
    have hPp : ∀ a : A, (⟨a, hAB a.2⟩ : kummerNormalization K A n m) ∈ P ↔ a ∈ p := fun a => by
      rw [← hPc]; exact Iff.rfl
    obtain ⟨M₀, hM₀, heq⟩ := exists_maximal_onor_locAt_of_prime K A hAK p hp n m P hP hPp
    obtain ⟨hreg, nb, hnb, hbd⟩ := hW M₀ hM₀
    obtain ⟨nb', hnb', hgg⟩ := hGG M₀ hM₀
    have hnbe : nb' = nb := funext fun i => Subtype.ext ((hnb' i).trans (hnb i).symm)
    obtain ⟨hregP, nbP, hnbP, hbdP, hggP⟩ := regular_boundary_isFreeStronglyGoodAt_congr heq K F n ⟨hreg, nb, hnb, hbd, hnbe ▸ hgg⟩
    have hgP : (⟨g, hAB g.2⟩ : kummerNormalization K A n m) ∉ P := fun h => hgp ((hPp g).1 h)
    let uP : localizationAt (kummerNormalization K A n m) P := ⟨(g : E), Slicing.mem_localizationAt_of_mem _ hP ⟨g, hAB g.2⟩⟩
    have huP : IsUnit uP := Slicing.isUnit_of_inv_mem uP g0
      ((Slicing.mem_localizationAt_iff _ P hP _).2 ⟨1, ⟨g, hAB g.2⟩, hgP, by
        show (g : E)⁻¹ = ((1 : kummerNormalization K A n m) : E) / (g : E); simp⟩)
    let x' : Fin r → localizationAt (kummerNormalization K A n m) P := fun i => uP * nbP i
    have himg : IsImageFamily x x' := fun i => by
      show (g : E) * (nbP i : E) = (g : E) * n i
      rw [hnbP i]
    have hbd' : CodimOne.Local.Statement.IsPartOfRegularSystem x' := (isPartOfRegularSystem_unit_mul_iff nbP (fun _ => uP) (fun _ => huP)).2 hbdP
    have hgg' : IsFreeStronglyGoodAt K F (localizationAt (kummerNormalization K A n m) P) x' :=
      (Slicing.isFreeStronglyGoodAt_units_mul_iff K F _ nbP (fun _ => uP) (fun _ => huP)).2 hggP
    obtain ⟨fR, hfRP, hfR⟩ := @hR k E _ _ _ _ (kummerNormalization K A n m) hBfg P hP hregP r x x' himg hbd'
    obtain ⟨fG, hfGP, hfG⟩ := hG k E K hAlg F hinv (kummerNormalization K A n m) hBfg hfracB P hP hregP r x x' himg hgg'
    have hfP : fR * fG ∉ P := fun h => (hP.mem_or_mem h).elim hfRP hfGP
    have hex : ¬ (P ⊔ Ideal.span {fR * fG}).comap (algebraMap A (kummerNormalization K A n m)) ≤ p := by
      intro hle
      obtain ⟨Q, hQI, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (P ⊔ Ideal.span {fR * fG}) hle
      have hPQ : P ≤ Q := le_trans le_sup_left hQI
      have hfQ : fR * fG ∈ Q := hQI (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hlt := Ideal.under_lt_under_of_integral_mem_sdiff (R := A) hPQ ⟨hfQ, hfP⟩
        (Algebra.IsIntegral.isIntegral (R := A) (fR * fG))
      change Ideal.under A P = p at hPc
      rw [hPc, hQp] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨h, hmem, hhp⟩ := SetLike.not_le_iff_exists.1 hex
    refine ⟨h, hhp, fun Q hQ hPQ hhQ => ?_⟩
    have hfQ : fR * fG ∉ Q := fun hf => hhQ (by
      have : P ⊔ Ideal.span {fR * fG} ≤ Q := sup_le hPQ ((Ideal.span_singleton_le_iff_mem Q).2 hf)
      exact this hmem)
    have hfRQ : fR ∉ Q := fun hf => hfQ (Q.mul_mem_right _ hf)
    have hfGQ : fG ∉ Q := fun hf => hfQ (Q.mul_mem_left _ hf)
    obtain ⟨hregQ, x'', himg'', hbd''⟩ := hfR Q hQ hPQ hfRQ
    exact ⟨hregQ, x'', himg'', hbd'', hfG Q hQ hPQ hfGQ x'' himg''⟩

  have hfinP : (p.primesOver (kummerNormalization K A n m)).Finite := Algebra.QuasiFinite.finite_primesOver p
  let hfun : Ideal (kummerNormalization K A n m) → A := fun P =>
    if hP : P ∈ p.primesOver (kummerNormalization K A n m) then Classical.choose (hclaim P hP.1 hP.2) else 1
  have hfun_spec : ∀ P (hP : P ∈ p.primesOver (kummerNormalization K A n m)), hfun P ∉ p ∧
      ∀ Q : Ideal (kummerNormalization K A n m), Q.IsPrime → P ≤ Q → algebraMap A (kummerNormalization K A n m) (hfun P) ∉ Q →
        ∃ _ : IsRegularLocalRing (localizationAt (kummerNormalization K A n m) Q), ∃ x'' : Fin r → localizationAt (kummerNormalization K A n m) Q,
          IsImageFamily x x'' ∧ CodimOne.Local.Statement.IsPartOfRegularSystem x'' ∧ IsFreeStronglyGoodAt K F (localizationAt (kummerNormalization K A n m) Q) x'' := by
    intro P hP
    simp only [hfun, dif_pos hP]
    exact Classical.choose_spec (hclaim P hP.1 hP.2)
  refine ⟨g * ∏ P ∈ hfinP.toFinset, hfun P, ?_, ?_⟩
  · have : g * ∏ P ∈ hfinP.toFinset, hfun P ∈ p.primeCompl :=
      Submonoid.mul_mem _ hgp (Submonoid.prod_mem _ fun P hP => (hfun_spec P (hfinP.mem_toFinset.1 hP)).1)
    exact this
  intro q hq hpq hfq
  have hgq : g ∉ q := fun h => hfq (q.mul_mem_right _ h)
  have hhq : ∀ P ∈ p.primesOver (kummerNormalization K A n m), hfun P ∉ q := fun P hP h => by
    apply hfq
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem hfun (hfinP.mem_toFinset.2 hP)
    rw [hc]
    exact q.mul_mem_left _ (q.mul_mem_right _ h)
  haveI : FaithfulSMul A (kummerNormalization K A n m) :=
    (faithfulSMul_iff_algebraMap_injective A (kummerNormalization K A n m)).2 (Subalgebra.inclusion_injective hAB)
  have hBT := onor_le_onor_locAt K A q hq n m
  have key : ∀ M : Ideal (kummerNormalization K (localizationAt A q) n m), M.IsMaximal →
      ∃ _ : IsRegularLocalRing (localizationAt (kummerNormalization K (localizationAt A q) n m) M), ∃ nb : Fin r → localizationAt (kummerNormalization K (localizationAt A q) n m) M,
        (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt K F (localizationAt (kummerNormalization K (localizationAt A q) n m) M) nb := by
    intro M hM
    have heq := locAt_onor_locAt_eq K A hAK q hq n m M
    refine regular_boundary_isFreeStronglyGoodAt_congr heq.symm K F n ?_
    set Q := M.comap (Subalgebra.inclusion hBT) with hQdef
    haveI hQ : Q.IsPrime := Ideal.comap_isPrime _ _
    have hpQ : p ≤ Q.under A := fun a ha => mem_maximal_of_mem_prime K A hAK q hq n m M hM a (hpq ha)
    obtain ⟨P, hPQ, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hpQ
    have hPmem : P ∈ p.primesOver (kummerNormalization K A n m) := ⟨hP, hlo⟩
    obtain ⟨-, hgood⟩ := hfun_spec P hPmem
    have hhQ : algebraMap A (kummerNormalization K A n m) (hfun P) ∉ Q :=
      not_mem_of_ne_top_of_not_mem_prime K A hAK q hq n m M hM.ne_top (hfun P) (hhq P hPmem)
    obtain ⟨hregQ, x'', himg, hbd, hgg⟩ := hgood Q hQ hPQ hhQ
    have hgQ : (⟨g, hAB g.2⟩ : kummerNormalization K A n m) ∉ Q := not_mem_of_ne_top_of_not_mem_prime K A hAK q hq n m M hM.ne_top g hgq
    let v : localizationAt (kummerNormalization K A n m) Q :=
      ⟨(g : E)⁻¹, (Slicing.mem_localizationAt_iff _ Q hQ _).2 ⟨1, ⟨g, hAB g.2⟩, hgQ, by simp⟩⟩
    have hv : IsUnit v := Slicing.isUnit_of_inv_mem v (inv_ne_zero g0) (by
      show ((g : E)⁻¹)⁻¹ ∈ localizationAt (kummerNormalization K A n m) Q
      rw [inv_inv]
      exact Slicing.mem_localizationAt_of_mem _ hQ ⟨g, hAB g.2⟩)
    refine ⟨hregQ, fun i => v * x'' i, fun i => ?_, (isPartOfRegularSystem_unit_mul_iff x'' (fun _ => v) (fun _ => hv)).2 hbd,
      (Slicing.isFreeStronglyGoodAt_units_mul_iff K F _ x'' (fun _ => v) (fun _ => hv)).2 hgg⟩
    show (g : E)⁻¹ * (x'' i : E) = n i
    rw [himg i]
    show (g : E)⁻¹ * ((g : E) * n i) = n i
    rw [inv_mul_cancel_left₀ g0]
  refine ⟨⟨hm, fun i => ?_, hnG, fun M hM => ?_⟩, fun M hM => ?_⟩
  · refine (Slicing.mem_localizationAt_iff A q hq _).2 ⟨⟨(g : E) * G i, hgG i⟩, g, hgq, ?_⟩
    show G i = (g : E) * G i / g
    field_simp
  · obtain ⟨hreg, nb, hnb, hbd, -⟩ := key M hM
    exact ⟨hreg, nb, hnb, hbd⟩
  · obtain ⟨-, nb, hnb, -, hgg⟩ := key M hM
    exact ⟨nb, hnb, hgg⟩

theorem weakVGSpreads_of_ggAtSpreads (hG : GGAtSpreads.{u}) : WeakVGSpreads.{u} := weakVGSpreads_of_regularBoundarySpreads_of_ggAtSpreads regularBoundarySpreads.{u} hG

end Foliation.AllRanks.Local.Uniformization
