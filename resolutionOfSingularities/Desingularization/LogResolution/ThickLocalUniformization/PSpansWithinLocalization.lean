import Desingularization.LogResolution.ThickLocalUniformization.CoordinateSystemDefs
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisOfFields
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

variable {p : ℕ} [hp : Fact p.Prime] {g F : Type u} [Field g] [Field F] [CharP F p] [Algebra g F]
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem hasPBasisComponentsIn_self {T : ι → F} {B : Subalgebra g F} (hT : ∀ i, T i ∈ B) (i : ι) : HasPBasisComponentsIn p T B (T i) := by
  have := hasPBasisComponentsIn_prod_pow (p := p) T B hT (Pi.single i 1)
  rwa [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
    pow_one] at this

theorem hasPBasisComponentsIn_one {T : ι → F} {B : Subalgebra g F} (hT : ∀ i, T i ∈ B) : HasPBasisComponentsIn p T B 1 := by
  simpa using hasPBasisComponentsIn_prod_pow (p := p) T B hT 0

theorem hasPBasisComponentsIn_sum_pMonomial_mul_pow {T : ι → F} {t : ι' → F} {B : Subalgebra g F} (hT : ∀ i, T i ∈ B)
    (ht : ∀ i, HasPBasisComponentsIn p T B (t i)) {a : (ι' → Fin p) → F} (ha : ∀ I, a I ∈ B) :
    HasPBasisComponentsIn p T B (∑ I, pMonomial p t I * a I ^ p) := by
  refine hasPBasisComponentsIn_sum T B _ _ fun I _ => hasPBasisComponentsIn_mul_pow T B ?_ (ha I)
  unfold pMonomial
  refine Finset.prod_induction _ (HasPBasisComponentsIn p T B) (fun _ _ => hasPBasisComponentsIn_mul T B hT) (hasPBasisComponentsIn_one hT) fun i _ => ?_
  induction (I i : ℕ) with
  | zero => simpa using hasPBasisComponentsIn_one hT
  | succ n ih => rw [pow_succ]; exact hasPBasisComponentsIn_mul T B hT ih (ht i)

theorem pSpansWithin_of_isRingOfFractionsIn {t : ι → F} {A B : Subalgebra g F} (h : IsRingOfFractionsIn A B) (hA : ∀ a ∈ A, HasPBasisComponentsIn p t B a) :
    PSpansWithin p (B : Set F) t := by
  intro f hf
  obtain ⟨b, hb, hb0, hbi, hfb⟩ := h.2 f hf
  have e : f = f * b * b ^ (p - 1) * b⁻¹ ^ p := by rw [← div_eq_mul_pow_mul_inv_pow (p := p) _ _ hb0, mul_div_cancel_right₀ _ hb0]
  rw [e]
  exact hasPBasisComponentsIn_mul_pow t B (hA _ (A.mul_mem hfb (A.pow_mem hb _))) hbi

omit hp [CharP F p] in
theorem isNoetherianRing_of_isRingOfFractionsIn {A B : Subalgebra g F} (hA : A.FG) (h : IsRingOfFractionsIn A B) : IsNoetherianRing B := by
  have : Algebra.FiniteType g A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing g A
  let M : Submonoid A :=
    { carrier := {a | (a : F) ≠ 0 ∧ (a : F)⁻¹ ∈ B}
      mul_mem' := fun {a b} ha hb => ⟨mul_ne_zero ha.1 hb.1, by
        show ((a : F) * b)⁻¹ ∈ B
        rw [mul_inv]; exact B.mul_mem ha.2 hb.2⟩
      one_mem' := ⟨one_ne_zero, by simpa using B.one_mem⟩ }
  let i : A →+* B := (Subalgebra.inclusion h.1).toRingHom
  have hu : ∀ y : M, IsUnit (i y) := fun y =>
    IsUnit.of_mul_eq_one ⟨_, y.2.2⟩ (Subtype.ext (mul_inv_cancel₀ y.2.1))
  have := IsLocalization.isNoetherianRing M (Localization M) inferInstance
  refine isNoetherianRing_of_surjective (Localization M) _ (IsLocalization.lift hu) ?_
  rintro ⟨f, hf⟩
  obtain ⟨b, hb, hb0, hbi, hfb⟩ := h.2 f hf
  refine ⟨IsLocalization.mk' _ (⟨f * b, hfb⟩ : A) (⟨⟨b, hb⟩, hb0, hbi⟩ : M), ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  exact Subtype.ext (mul_comm f b)

theorem pSpansWithin_sup_adjoin {t : ι → F} {A : Subalgebra g F} {T : ι' → F} {S : Set F} (hA : PSpansWithin p (A : Set F) t)
    (hT : ∀ i, T i ∈ A ⊔ Algebra.adjoin g S) (ht : ∀ i, t i ∈ Set.range T) (hS : S ⊆ Set.range T) :
    PSpansWithin p ((A ⊔ Algebra.adjoin g S : Subalgebra g F) : Set F) T := by
  have h1 : ∀ a ∈ A, HasPBasisComponentsIn p T (A ⊔ Algebra.adjoin g S) a := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := hA a ha
    exact hasPBasisComponentsIn_sum_pMonomial_mul_pow hT (fun i => by obtain ⟨j, hj⟩ := ht i; exact hj ▸ hasPBasisComponentsIn_self hT j)
      fun I => (le_sup_left : A ≤ _) (hc I)
  intro f hf
  have e : A ⊔ Algebra.adjoin g S = Algebra.adjoin g ((A : Set F) ∪ S) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  have hf' : f ∈ Algebra.adjoin g ((A : Set F) ∪ S) := e ▸ hf
  show HasPBasisComponentsIn p T _ f
  clear hf
  induction hf' using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · exact h1 z hz
    · obtain ⟨j, rfl⟩ := hS hz; exact hasPBasisComponentsIn_self hT j
  | algebraMap c => exact h1 _ (A.algebraMap_mem c)
  | add a b _ _ ha hb => exact hasPBasisComponentsIn_add T _ ha hb
  | mul a b _ _ ha hb => exact hasPBasisComponentsIn_mul T _ hT ha hb

theorem pSpansWithinRingOfFractions : PSpansWithinRingOfFractions.{u} := by
  intro p _ g F _ _ _ _ A
  refine ⟨fun t B h hA => pSpansWithin_of_isRingOfFractionsIn h fun a ha => hasPBasisComponentsIn_of_le h.1 (hA a ha), fun B hA h => isNoetherianRing_of_isRingOfFractionsIn hA h,
    fun t N a ht hA => pSpansWithin_sup_adjoin hA ?_ (fun i => ⟨Sum.inl i, rfl⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩), ?_⟩
  · rintro (i | i)
    · exact (le_sup_left : A ≤ _) (ht i)
    · exact (le_sup_right : Algebra.adjoin g _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  intro v D N t a B hfg ht hA hB hv hth hpb
  have hT : ∀ i, Fin.append t a i ∈ A ⊔ Algebra.adjoin g (Set.range a) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact (le_sup_left : A ≤ _) (ht i)
    · rw [Fin.append_right]; exact (le_sup_right : Algebra.adjoin g _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have h1 := pSpansWithin_sup_adjoin (p := p) hA hT (fun i => ⟨Fin.castAdd N i, Fin.append_left _ _ _⟩)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.natAdd D i, Fin.append_right _ _ _⟩)
  have hfg' : (A ⊔ Algebra.adjoin g (Set.range a)).FG :=
    hfg.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range a, rfl⟩)
  exact ⟨hth, hpb, pSpansWithin_of_isRingOfFractionsIn hB fun z hz => hasPBasisComponentsIn_of_le hB.1 (h1 z hz), fun i => hB.1 (hT i), fun f hf => hv f hf,
    isNoetherianRing_of_isRingOfFractionsIn hfg' hB⟩

omit hp [CharP F p] in
theorem exists_mul_mem_of_mem_centerLocalizationSet {v : Valuation F ℝ≥0} {O : Subalgebra g F} {J : Type*} [Fintype J] (c : J → F)
    (hc : ∀ j, c j ∈ centerLocalizationSet v (O : Set F)) : ∃ h ∈ O, v h = 1 ∧ ∀ j, c j * h ∈ O := by
  classical
  choose a ha d hd hd1 e using hc
  refine ⟨∏ j, d j, Subalgebra.prod_mem _ fun z _ => hd _, by simp [map_prod, hd1], fun j => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j), ← mul_assoc, e j,
    div_mul_cancel₀ _ (ne_zero_of_valuation_eq_one (hd1 j))]
  exact O.mul_mem (ha _) (Subalgebra.prod_mem _ fun z _ => hd _)

omit hp [CharP F p] in
theorem mem_sup_adjoin_inv_iff {O : Subalgebra g F} {h : F} (hO : h ∈ O) (h0 : h ≠ 0) (f : F) :
    f ∈ O ⊔ Algebra.adjoin g {h⁻¹} ↔ ∃ n : ℕ, f * h ^ n ∈ O := by
  constructor
  · intro hf
    have e : O ⊔ Algebra.adjoin g {h⁻¹} = Algebra.adjoin g ((O : Set F) ∪ {h⁻¹}) := by
      rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    rw [e] at hf
    induction hf using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | hz
      · exact ⟨0, by simpa using hz⟩
      · rw [Set.mem_singleton_iff.1 hz]; exact ⟨1, by rw [pow_one, inv_mul_cancel₀ h0]; exact O.one_mem⟩
    | algebraMap c => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      rw [show (a + b) * h ^ (n + m) = a * h ^ n * h ^ m + b * h ^ m * h ^ n by ring]
      exact O.add_mem (O.mul_mem hn (O.pow_mem hO _)) (O.mul_mem hm (O.pow_mem hO _))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      rw [show a * b * h ^ (n + m) = a * h ^ n * (b * h ^ m) by ring]
      exact O.mul_mem hn hm
  · rintro ⟨n, hn⟩
    rw [show f = f * h ^ n * h⁻¹ ^ n by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]]
    exact Subalgebra.mul_mem _ ((le_sup_left : O ≤ _) hn)
      (Subalgebra.pow_mem _ ((le_sup_right : Algebra.adjoin g {h⁻¹} ≤ _)
        (Algebra.subset_adjoin (Set.mem_singleton h⁻¹))) _)

theorem pSpansWithinBasicOpen : PSpansWithinBasicOpen.{u} := by
  intro p _ g K _ _ _ _ _ hg v ι _ _ t O hO ht hsp
  obtain ⟨n, G, hG, hall⟩ := exists_fin_hasPBasisComponentsIn_of_fg (p := p) hg O hO
  have hm : ∀ J, pMonomial p G J ∈ O := fun J => Subalgebra.prod_mem _ fun i _ => O.pow_mem (hG i) _
  choose c hcd hc using fun J => hsp _ (le_centerLocalization (v := v) O (hm J))
  obtain ⟨h, hhO, h1, hh⟩ := exists_mul_mem_of_mem_centerLocalizationSet (v := v) (O := O)
    (Sum.elim t fun z : (Fin n → Fin p) × (ι → Fin p) => c z.1 z.2) (by rintro (i | z); exacts [ht i, hcd _ _])
  have h0 := ne_zero_of_valuation_eq_one h1
  have hmem := mem_sup_adjoin_inv_iff hhO h0
  have hinv : h⁻¹ ∈ O ⊔ Algebra.adjoin g {h⁻¹} :=
    (le_sup_right : Algebra.adjoin g {h⁻¹} ≤ _) (Algebra.subset_adjoin (Set.mem_singleton h⁻¹))
  refine ⟨h, hhO, h1, O ⊔ Algebra.adjoin g {h⁻¹}, hO.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩),
    le_sup_left, hmem, fun i => (hmem _).2 ⟨1, by simpa using hh (Sum.inl i)⟩, pSpansWithin_of_isRingOfFractionsIn (A := O) ⟨le_sup_left, ?_⟩ ?_⟩
  · intro f hf
    obtain ⟨m, hm'⟩ := (hmem f).1 hf
    exact ⟨h ^ m, O.pow_mem hhO _, pow_ne_zero _ h0, by rw [← inv_pow]; exact Subalgebra.pow_mem _ hinv _, hm'⟩
  · intro a ha
    obtain ⟨y, hy, rfl⟩ := hall a ha
    refine hasPBasisComponentsIn_sum t _ _ _ fun J _ => hasPBasisComponentsIn_mul_pow t _ ⟨c J, fun I => (hmem _).2 ⟨1, ?_⟩, hc J⟩
      ((le_sup_left : O ≤ _) (hy J))
    simpa using hh (Sum.inr (J, I))

end Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
