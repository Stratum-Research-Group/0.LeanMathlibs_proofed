import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs
import Foliation.Curves.Local.Uniformization.ChartGaloisRingParameters
import Foliation.Curves.Local.Uniformization.GoodDerivationOnChartGaloisRing
import Foliation.Curves.Local.Uniformization.InertiaRootsOfUnity
import Foliation.Curves.Local.Uniformization.RegularParametersCotangent

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

section Aux

theorem exists_unit_mul_monomial_of_isUnitTimesMonomial {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L)
    {r : ℕ} (x : Fin r → S) (hx : ∀ i, (x i : L) ≠ 0) {c : S}
    (h : Statement.RankOne.IsUnitTimesMonomial (S : Set L) (fun i => (x i : L)) (c : L)) :
    ∃ (ε : Sˣ) (a b : Fin r → ℕ), c * ∏ i, x i ^ b i = ε * ∏ i, x i ^ a i := by
  obtain ⟨v, hv, hv0, hvi, e, he⟩ := h
  let ε : Sˣ := ⟨⟨v, hv⟩, ⟨v⁻¹, hvi⟩, Subtype.ext (mul_inv_cancel₀ hv0),
    Subtype.ext (inv_mul_cancel₀ hv0)⟩
  refine ⟨ε, fun i => (e i).toNat, fun i => (-e i).toNat, Subtype.ext ?_⟩
  push_cast
  show (c : L) * ∏ i, (x i : L) ^ (-e i).toNat = v * ∏ i, (x i : L) ^ (e i).toNat
  rw [he, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i)]
  congr 1
  omega

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem algEquiv_eq_of_eqOn_chartGaloisRing (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} {G : Finset Ω}
    (h : DescentConditions c G) (σ τ : chartGaloisField c ≃ₐ[K] chartGaloisField c)
    (hS : ∀ s : chartGaloisField c, s ∈ chartGaloisRing c → σ s = τ s) : σ = τ := by
  have hF := hstd.2
  have hc := h.isChart
  let E0 : IntermediateField K (chartGaloisField c) :=
    (AlgHom.equalizer σ.toAlgHom τ.toAlgHom).toIntermediateField
      (fun x hx => by
        show σ x⁻¹ = τ x⁻¹
        rw [map_inv₀, map_inv₀]
        exact congrArg _ hx)
  have hmem : ∀ w : chartGaloisField c, w ∈ E0 ↔ σ w = τ w := fun w => Iff.rfl
  have hSE : ∀ s : chartGaloisField c, s ∈ chartGaloisRing c → s ∈ E0 := fun s hs => (hmem s).2 (hS s hs)
  have hxE : ∀ i, chartParamInField c i ∈ E0 := fun i => hSE _ (chartParamInRing c i).2
  have hprodE : ∀ m : Fin F.valueRank → ℤ, (∏ i, chartParamInField c i ^ m i) ∈ E0 := fun m =>
    prod_mem fun i _ => zpow_mem (hxE i) _
  have hgen : chartGaloisField c ≤ E0.map (chartGaloisField c).val := by
    show IntermediateField.adjoin K _ ≤ _
    apply IntermediateField.adjoin_le_iff.2
    intro z hz
    have hzK : z ∈ chartGaloisField c := mem_chartGaloisField_of_generator c hz
    suffices hZ : (⟨z, hzK⟩ : chartGaloisField c) ∈ E0 from (IntermediateField.mem_map _).2 ⟨_, hZ, rfl⟩
    rcases hz with (⟨i, rfl⟩ | hz) | hz
    · exact hxE i
    · exact hSE _ (mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity z hz))
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hz
      have haK : c.center q ∈ chartGaloisField c := mem_chartGaloisField_of_generator c
        (Or.inr (Set.mem_iUnion.2 ⟨q, mem_conjugates_self hstd h.isTower (hc.isBlockData q.1 q.2).1⟩))
      have hAE : (⟨c.center q, haK⟩ : chartGaloisField c) ∈ E0 := by
        obtain ⟨n, hn⟩ := hc.center_mem q
        set X : chartGaloisField c := ∏ i, chartParamInField c i with hXdef
        have hX0 : X ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h0 =>
          chartParam_ne_zero hstd hc i (congrArg Subtype.val h0)
        have hXE : X ∈ E0 := prod_mem fun i _ => hxE i
        have hXA : X ^ n * ⟨c.center q, haK⟩ ∈ E0 := by
          refine hSE _ ?_
          show ((X ^ n * ⟨c.center q, haK⟩ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
          have e : ((X ^ n * ⟨c.center q, haK⟩ : chartGaloisField c) : Ω) = c.monomialProd ^ n * c.center q := by
            rw [IntermediateField.coe_mul, IntermediateField.coe_pow, hXdef,
              IntermediateField.coe_prod]
            rfl
          rw [e]
          exact ring_monotone c (le_of_lt q.1.isLt) hn
        have e : (⟨c.center q, haK⟩ : chartGaloisField c) = (X ^ n * ⟨c.center q, haK⟩) / X ^ n := by
          field_simp
        rw [e]
        exact div_mem hXA (pow_mem hXE n)
      by_cases hza : z = c.center q
      · subst hza
        exact hAE
      · obtain ⟨-, hγL, hm1, -, -⟩ := (h.centre_sub_conjugate_isMonomialTimesUnit q z hq hza).1
        set v := addValReal (c.center q - z)
        have hγ : v ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc hγL
        have hMK : F.valuePow (-v) ∈ chartGaloisField c := xpow_mem_chartGaloisField hF hc (neg_mem hγL)
        have hM0 : (⟨F.valuePow (-v), hMK⟩ : chartGaloisField c) ≠ 0 := fun h0 =>
          hF.valuePow_ne_zero _ (neg_mem hγ) (congrArg Subtype.val h0)
        have hME : (⟨F.valuePow (-v), hMK⟩ : chartGaloisField c) ∈ E0 := by
          obtain ⟨m, hm⟩ := exists_intCoeffs_of_mem_lattice (neg_mem hγL)
          have e : (⟨F.valuePow (-v), hMK⟩ : chartGaloisField c) = ∏ i, chartParamInField c i ^ m i := by
            apply Subtype.ext
            show F.valuePow (-v) = _
            rw [coe_prod_chartParamInField_zpow, hm, (xpow_intCombination_eq_prod hF hc m).1]
          rw [e]
          exact hprodE m
        have hMD : (⟨F.valuePow (-v), hMK⟩ : chartGaloisField c) * (⟨c.center q, haK⟩ - ⟨z, hzK⟩) ∈ E0 := by
          refine hSE _ ?_
          show F.valuePow (-v) * (c.center q - z) ∈ c.stageRing T.numBlocks
          exact ring_monotone c (le_of_lt q.1.isLt) hm1
        have e : (⟨z, hzK⟩ : chartGaloisField c) = ⟨c.center q, haK⟩ -
            ((⟨F.valuePow (-v), hMK⟩ : chartGaloisField c) * (⟨c.center q, haK⟩ - ⟨z, hzK⟩)) / ⟨F.valuePow (-v), hMK⟩ := by
          field_simp
          ring
        rw [e]
        exact sub_mem hAE (div_mem hMD hME)
  refine AlgEquiv.ext fun w => ?_
  obtain ⟨y, hy, hyw⟩ := (IntermediateField.mem_map _).1 (hgen w.2)
  have e : y = w := Subtype.ext hyw
  rw [← e]
  exact (hmem y).1 hy

end Aux

set_option maxHeartbeats 1000000 in

theorem forallInertiaActsByRootsOfUnity : ForallInertiaActsByRootsOfUnity.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5 hL
  classical
  have hstd := h5.isStandardFramedSetup
  have hF := hstd.2
  have h := h5.descentConditions
  have hc := h.isChart
  let _ := chartGaloisFieldAlgebra ι h5.embedding_mem c

  have hfixK : ∀ (σ : chartGaloisField c ≃ₐ[K₀] chartGaloisField c) (z : K),
      σ (algebraMap K (chartGaloisField c) z) = algebraMap K (chartGaloisField c) z := by
    intro σ z
    obtain ⟨a, ha⟩ := h5.embedding_surj z z.2
    have e : algebraMap K (chartGaloisField c) z = algebraMap K₀ (chartGaloisField c) a :=
      Subtype.ext (by rw [coe_algebraMap_chartGaloisFieldAlgebra, ha]; rfl)
    rw [e, σ.commutes]
  let toKa : (chartGaloisField c ≃ₐ[K₀] chartGaloisField c) → (chartGaloisField c ≃ₐ[K] chartGaloisField c) := fun σ =>
    { σ.toRingEquiv with commutes' := hfixK σ }
  have hxL0 : ∀ i, chartParamInField c i ≠ 0 := fun i h0 => chartParam_ne_zero hstd hc i (congrArg Subtype.val h0)

  have hzeta : ∀ (σ : chartGaloisField c ≃ₐ[K] chartGaloisField c) i, (σ (chartParamInField c i) * (chartParamInField c i)⁻¹) ^ coordLatticeIndex c = 1 := by
    intro σ i
    have hXN : chartParamInField c i ^ coordLatticeIndex c = algebraMap K (chartGaloisField c) ⟨c.monomial i ^ coordLatticeIndex c, chartParam_pow_coordLatticeIndex_mem hstd hc i⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_pow]; rfl)
    have h1 : σ (chartParamInField c i) ^ coordLatticeIndex c = chartParamInField c i ^ coordLatticeIndex c := by rw [← map_pow, hXN, σ.commutes]
    rw [mul_pow, inv_pow, h1]
    exact mul_inv_cancel₀ (pow_ne_zero _ (hxL0 i))
  refine ⟨fun σ _ i => ⟨σ (chartParamInField c i) * (chartParamInField c i)⁻¹, ⟨coordLatticeIndex c, coordLatticeIndex_pos hstd hc, hzeta (toKa σ) i⟩,
    by rw [mul_assoc, inv_mul_cancel₀ (hxL0 i), mul_one]⟩, ?_⟩
  intro σ τ hσ hτ hστ

  have : IsRegularLocalRing (chartGaloisRing c) := hL.1
  have : CharZero k := hstd.1.1
  let _ : Algebra ℚ (chartGaloisRing c) := ((algebraMap k (chartGaloisRing c)).comp (algebraMap ℚ k)).toAlgebra
  have : FiniteDimensional K (chartGaloisField c) := (finiteDimensional_isGalois_chartGaloisField hstd h5.valueGroupAndRankBounds h).1
  obtain ⟨uS, huS, hmS, hdim⟩ := forallChartGaloisRingParamsGenerate ι D₀ ν₀ c G D γ Φ₀ h5 hL

  let y : Fin F.valueRank ⊕ T.Index → chartGaloisRing c := Sum.elim (chartParamInRing c) uS
  have hspan : Ideal.span (Set.range y) = maximalIdeal (chartGaloisRing c) := by
    rw [hmS, Set.Sum.elim_range]
  have hdimy : ringKrullDim (chartGaloisRing c) = (Fintype.card (Fin F.valueRank ⊕ T.Index) : WithBot ℕ∞) := by
    rw [hdim, Fintype.card_sum, Fintype.card_fin]
    rfl
  have hy : ∀ l, y l ∈ maximalIdeal (chartGaloisRing c) := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  have hli := linearIndependent_toCotangent_of_regularParameters y hspan hdimy hy
  have hxS0 : ∀ i, chartParamInRing c i ≠ 0 := fun i h0 => hxL0 i (congrArg Subtype.val h0)
  have hprime : ∀ i, Prime (chartParamInRing c i) := fun i =>
    (Ideal.span_singleton_prime (hxS0 i)).1
      (IsRegularLocalRing.isPrime_span_singleton y hy hli (Sum.inl i))
  have hndvd : ∀ i j, i ≠ j → ¬ chartParamInRing c i ∣ chartParamInRing c j := fun i j hij hd =>
    IsRegularLocalRing.notMem_span_singleton y hy hli (i := Sum.inl i) (j := Sum.inl j)
      (fun e => hij (Sum.inl_injective e)) (Ideal.mem_span_singleton.2 hd)

  let eqv := Fintype.equivFin T.Index
  let u' : Fin (Fintype.card T.Index) → chartGaloisRing c := uS ∘ eqv.symm
  have hm : maximalIdeal (chartGaloisRing c) = Ideal.span (Set.range (chartParamInRing c) ∪ Set.range u') := by
    rw [hmS, EquivLike.range_comp uS eqv.symm]

  let Γ : Subgroup (chartGaloisField c ≃ₐ[K] chartGaloisField c) :=
    { carrier := {g | ∀ s, s ∈ chartGaloisRing c ↔ g s ∈ chartGaloisRing c}
      mul_mem' := fun {a b} ha hb s => (hb s).trans (ha (b s))
      one_mem' := fun s => Iff.rfl
      inv_mem' := fun {a} ha s => by
        have e := ha (a⁻¹ s)
        rw [show a (a⁻¹ s) = s from AlgEquiv.apply_symm_apply a s] at e
        exact e.symm }
  let res : Γ → RingAut (chartGaloisRing c) := fun g =>
    { toFun := fun s => ⟨(g : chartGaloisField c ≃ₐ[K] chartGaloisField c) s, (g.2 s).1 s.2⟩
      invFun := fun s => ⟨(g : chartGaloisField c ≃ₐ[K] chartGaloisField c).symm s, (g.2 _).2 (by simp)⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun s => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let actS : Γ →* RingAut (chartGaloisRing c) :=
    { toFun := res
      map_one' := RingEquiv.ext fun s => Subtype.ext rfl
      map_mul' := fun a b => RingEquiv.ext fun s => Subtype.ext rfl }
  have hact : ∀ (g : Γ) (s : chartGaloisRing c), ((actS g s : chartGaloisRing c) : chartGaloisField c) =
      (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) s := fun _ _ => rfl

  let gOf : ∀ ρ : chartGaloisField c ≃ₐ[K₀] chartGaloisField c,
      Statement.RankOne.IsInInertia (chartGaloisRing c : Set (chartGaloisField c)) ρ → Γ := fun ρ hρ =>
    ⟨toKa ρ, fun s => hρ.1 s⟩
  have hIn : ∀ ρ hρ, gOf ρ hρ ∈ inertiaSet actS := by
    intro ρ hρ s hu
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    have ht' : (ρ (s : chartGaloisField c) - s) * (t : chartGaloisField c) = 1 := congrArg Subtype.val ht
    rcases hρ.2 s s.2 with h0 | hinv
    · rw [h0, zero_mul] at ht'
      exact zero_ne_one ht'
    · apply hinv
      rw [← eq_inv_of_mul_eq_one_right ht']
      exact t.2

  have hζmem : ∀ (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) i, g (chartParamInField c i) * (chartParamInField c i)⁻¹ ∈ chartGaloisRing c := by
    intro g i
    refine mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity _ ?_)
    have e := congrArg Subtype.val (hzeta g i)
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using e
  have hζimem : ∀ (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) i, (g (chartParamInField c i) * (chartParamInField c i)⁻¹)⁻¹ ∈ chartGaloisRing c := by
    intro g i
    refine mem_ring_of_mem_kap c (h.hasCoordIndexRootsOfUnity _ ?_)
    have e := congrArg Subtype.val (show ((g (chartParamInField c i) * (chartParamInField c i)⁻¹)⁻¹) ^ coordLatticeIndex c = 1 by
      rw [inv_pow, hzeta g i, inv_one])
    simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using e
  have hζne : ∀ (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) i, g (chartParamInField c i) * (chartParamInField c i)⁻¹ ≠ 0 := fun g i =>
    mul_ne_zero ((map_ne_zero g).2 (hxL0 i)) (inv_ne_zero (hxL0 i))
  let ζS : Γ → Fin F.valueRank → (chartGaloisRing c)ˣ := fun g i =>
    ⟨⟨_, hζmem g i⟩, ⟨_, hζimem g i⟩, Subtype.ext (mul_inv_cancel₀ (hζne g i)),
      Subtype.ext (inv_mul_cancel₀ (hζne g i))⟩
  have hζS : ∀ g i, (((ζS g i : chartGaloisRing c)) : chartGaloisField c) =
      (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) (chartParamInField c i) * (chartParamInField c i)⁻¹ := fun _ _ => rfl
  have hζ : ∀ g i, actS g (chartParamInRing c i) = ζS g i * chartParamInRing c i := by
    intro g i
    apply Subtype.ext
    show (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) (chartParamInField c i) = ((g : chartGaloisField c ≃ₐ[K] chartGaloisField c) (chartParamInField c i) * (chartParamInField c i)⁻¹) * chartParamInField c i
    rw [mul_assoc, inv_mul_cancel₀ (hxL0 i), mul_one]

  let mρ : T.Index → Fin F.valueRank → ℤ := fun p => (exists_intCoeffs_of_mem_lattice (hc.radius_mem_lattice p)).choose
  have hmρ : ∀ p, c.radius p = ∑ i, (mρ p i : ℝ) * c.exponent i := fun p =>
    (exists_intCoeffs_of_mem_lattice (hc.radius_mem_lattice p)).choose_spec
  let e' : Fin (Fintype.card T.Index) → Fin F.valueRank → ℤ := fun j => mρ (eqv.symm j)
  let cc : Γ → Fin (Fintype.card T.Index) → chartGaloisRing c := fun g j =>
    ((∏ i, ζS g i ^ e' j i : (chartGaloisRing c)ˣ) : chartGaloisRing c) * actS g (u' j) - u' j
  have hu : ∀ g j, actS g (u' j) = ↑(∏ i, ζS g i ^ e' j i)⁻¹ * (u' j + cc g j) := by
    intro g j
    simp only [cc, add_sub_cancel, Units.inv_mul_cancel_left]

  let φ : (chartGaloisRing c)ˣ →* (chartGaloisField c)ˣ := Units.map ((chartGaloisRing c).val : chartGaloisRing c →* chartGaloisField c)
  have hUK : ∀ g j, ((((∏ i, ζS g i ^ e' j i : (chartGaloisRing c)ˣ) : chartGaloisRing c)) : chartGaloisField c) =
      ∏ i, ((g : chartGaloisField c ≃ₐ[K] chartGaloisField c) (chartParamInField c i) * (chartParamInField c i)⁻¹) ^ e' j i := by
    intro g j
    have e1 : ((((∏ i, ζS g i ^ e' j i : (chartGaloisRing c)ˣ) : chartGaloisRing c)) : chartGaloisField c) =
        ((φ (∏ i, ζS g i ^ e' j i) : (chartGaloisField c)ˣ) : chartGaloisField c) := rfl
    rw [e1, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have hcc : ∀ g j, cc g j = 0 ∨ ∃ (ε : (chartGaloisRing c)ˣ) (a b : Fin F.valueRank → ℕ),
      cc g j * ∏ i, chartParamInRing c i ^ b i = ε * ∏ i, chartParamInRing c i ^ a i := by
    intro g j
    set p := eqv.symm j with hpdef
    set σg : chartGaloisField c ≃ₐ[K] chartGaloisField c := (g : chartGaloisField c ≃ₐ[K] chartGaloisField c) with hσg
    obtain ⟨-, ζ, -, hζx, hζm, hp⟩ := chartGaloisAct_on_params hstd h5.valueGroupAndRankBounds h5.chartRingsRegularHenselisation h σg
    obtain ⟨-, -, -, m', hm', hρact, hid, hcc', -, -⟩ := hp p
    have hζeq : ∀ i, ((σg (chartParamInField c i) * (chartParamInField c i)⁻¹ : chartGaloisField c) : Ω) = ζ i := by
      intro i
      have h1 := (hζx i).2
      rw [show c.monomial i = ((chartParamInField c i : chartGaloisField c) : Ω) from rfl, chartGaloisAct_coe] at h1
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, h1]
      exact mul_inv_cancel_right₀ (chartParam_ne_zero hstd hc i) (ζ i)
    have hρ : c.radius p ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc (hc.radius_mem_lattice p)
    have hM0 : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ hρ

    have hZ : ((((∏ i, ζS g i ^ e' j i : (chartGaloisRing c)ˣ) : chartGaloisRing c) : chartGaloisField c) : Ω) =
        ∏ i, ζ i ^ m' i := by
      rw [hUK, IntermediateField.coe_prod]
      have h2 := (hζm (mρ p)).2
      rw [← hmρ p, hρact] at h2
      have h3 := mul_right_cancel₀ hM0 h2
      rw [h3]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hζeq i]
      exact map_zpow₀ (chartGaloisField c).val _ _
    have hZ0 : ∏ i, ζ i ^ m' i ≠ 0 := by
      rw [← hZ]
      intro h0
      exact (((∏ i, ζS g i ^ e' j i : (chartGaloisRing c)ˣ)).ne_zero)
        (Subtype.ext (Subtype.ext h0))
    set ccΩ := F.valuePow (-c.radius p) * (c.center p - chartGaloisAct σg (c.center p)) with hccΩ
    have hcoe : ((cc g j : chartGaloisField c) : Ω) = ccΩ := by
      have e1 : ((cc g j : chartGaloisField c) : Ω) =
          ((((∏ i, ζS g i ^ e' j i : (chartGaloisRing c)ˣ) : chartGaloisRing c) : chartGaloisField c) : Ω) *
            ((σg ((uS p : chartGaloisRing c) : chartGaloisField c) : chartGaloisField c) : Ω) - (((uS p : chartGaloisRing c) : chartGaloisField c) : Ω) :=
        rfl
      rw [e1, ← chartGaloisAct_coe, huS p, hZ, hid, ← mul_assoc, mul_inv_cancel₀ hZ0, one_mul, add_sub_cancel_left]
    rcases hcc' with h0 | hMU
    · left
      exact Subtype.ext (Subtype.ext (hcoe.trans h0))
    · right
      obtain ⟨hne, hγL, hm1, hm2, -⟩ := hMU
      generalize hvdef : addValReal ccΩ = v at hγL hm1 hm2
      have hγ : v ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat hc hγL
      have hzK : ccΩ ∈ chartGaloisField c := by rw [← hcoe]; exact (cc g j : chartGaloisField c).2
      have hvR : F.valuePow (-v) * ccΩ ∈ c.stageRing T.numBlocks := ring_monotone c (le_of_lt p.1.isLt) hm1
      have hvK : F.valuePow (-v) * ccΩ ∈ chartGaloisField c := mul_mem (xpow_mem_chartGaloisField hF hc (neg_mem hγL)) hzK
      have hv0 : F.valuePow (-v) * ccΩ ≠ 0 := mul_ne_zero (hF.valuePow_ne_zero _ (neg_mem hγ)) hne
      have hviR : (F.valuePow (-v) * ccΩ)⁻¹ ∈ c.stageRing T.numBlocks := by
        rw [mul_inv, xpow_neg hF hγ, inv_inv]
        exact ring_monotone c (le_of_lt p.1.isLt) hm2
      have hz : ccΩ = (F.valuePow (-v) * ccΩ) * F.valuePow v := by
        rw [xpow_neg hF hγ]
        field_simp [hF.valuePow_ne_zero _ hγ]
      have hutm := isUnitTimesMonomial_of_unit_mul_xpow hF hc hzK hvR hvK hv0 hviR hγL hz
      have key : ((cc g j : chartGaloisRing c) : chartGaloisField c) = ⟨ccΩ, hzK⟩ := Subtype.ext hcoe
      have H : Statement.RankOne.IsUnitTimesMonomial (chartGaloisRing c : Set (chartGaloisField c))
          (fun i => ((chartParamInRing c i : chartGaloisRing c) : chartGaloisField c)) ((cc g j : chartGaloisRing c) : chartGaloisField c) := by
        rw [key]
        exact hutm
      exact exists_unit_mul_monomial_of_isUnitTimesMonomial (chartGaloisRing c) (chartParamInRing c) (fun i => hxL0 i) (c := cc g j) H

  have hσI := hIn σ hσ
  have hτI := hIn τ hτ
  have hζστ : ζS (gOf σ hσ) = ζS (gOf τ hτ) := by
    funext i
    apply Units.ext
    apply Subtype.ext
    rw [hζS, hζS]
    show σ (chartParamInField c i) * (chartParamInField c i)⁻¹ = τ (chartParamInField c i) * (chartParamInField c i)⁻¹
    rw [hστ i]
  have hacteq := inertiaSet_act_eq_of_zeta_eq (chartParamInRing c) u' actS ζS e' cc hm hprime hndvd hζ hu hcc
    hσI hτI hζστ
  have hKa : toKa σ = toKa τ := by
    refine algEquiv_eq_of_eqOn_chartGaloisRing hstd h (toKa σ) (toKa τ) fun s hs => ?_
    have e := congrArg Subtype.val (DFunLike.congr_fun hacteq ⟨s, hs⟩)
    exact e
  exact AlgEquiv.ext fun z => DFunLike.congr_fun hKa z

end Foliation.Curves.Local.Uniformization
