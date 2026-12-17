import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.CotangentSpaceToKaehler
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.DifferentialRankCount
open IsLocalRing KaehlerDifferential TensorProduct Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Module
universe w

theorem finrank_kaehlerDifferential_eq_of_isPBasis (p : ℕ) [Fact p.Prime] (k : Type w) [Field k] [CharP k p] [I : Algebra ℤ k] {d : ℕ} (b : Fin d → k)
    (hb : IsPBasis p b) : finrank k Ω[k⁄ℤ] = d := by
  obtain rfl : I = Ring.toIntAlgebra k := Subsingleton.elim _ _
  obtain ⟨B, -⟩ := MixedTaylorPresentation.PBasisKaehler.exists_basis_kaehlerDifferential_of_isPBasisOfRing p b ((isPBasis_iff_isPBasisOfRing b).1 hb)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

theorem ringKrullDim_add_eq_finrank_kaehlerDifferential (p : ℕ) [Fact p.Prime] (E : Type w) [CommRing E] [IsRegularLocalRing E] [CharP E p] [CharP (ResidueField E) p]
    [Module.Finite (ResidueField E) (ResidueField E ⊗[E] Ω[E⁄ℤ])] {d : ℕ} (b : Fin d → ResidueField E) (hb : IsPBasis p b) :
    ringKrullDim E + d = (finrank (ResidueField E) (ResidueField E ⊗[E] Ω[E⁄ℤ]) : ℕ) := by
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  have hs : Function.Surjective (algebraMap E (ResidueField E)) := residue_surjective
  let g : maximalIdeal E →ₗ[E] ResidueField E ⊗[E] Ω[E⁄ℤ] :=
    kerToTensor ℤ E (ResidueField E) ∘ₗ Submodule.inclusion (ker_residue (R := E)).ge
  let f : CotangentSpace E →ₗ[ResidueField E] ResidueField E ⊗[E] Ω[E⁄ℤ] :=
    (Ideal.Cotangent.lift g fun x y => by
      show (1 : ResidueField E) ⊗ₜ[E] D ℤ E (x.1 * y.1) = 0
      rw [Derivation.leibniz, tmul_add, tmul_smul, tmul_smul, smul_tmul', smul_tmul', Algebra.smul_def,
        Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff _).2 x.2, (residue_eq_zero_iff _).2 y.2]
      simp).extendScalarsOfSurjective hs
  have hf : ∀ x, f ((maximalIdeal E).toCotangent x) = 1 ⊗ₜ D ℤ E x := fun _ => rfl
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy => by
    obtain ⟨x, rfl⟩ := (maximalIdeal E).toCotangent_surjective y
    rw [Ideal.toCotangent_eq_zero]
    refine FlatnessAndRegularity.cotangentSpaceToKaehler_injective p E x x.2 ?_
    have := congrArg ((KaehlerDifferential.map ℤ (ZMod p) E E).lTensor (ResidueField E)) (hf x ▸ hy)
    simpa using this
  have hr : LinearMap.range f = LinearMap.ker (mapBaseChange ℤ E (ResidueField E)) := by
    ext v
    rw [LinearMap.mem_ker, exact_kerCotangentToTensor_mapBaseChange ℤ E _ hs v]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (maximalIdeal E).toCotangent_surjective y
      exact ⟨Ideal.toCotangent _ ⟨x, (ker_residue (R := E)).ge x.2⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ y
      exact ⟨Ideal.toCotangent _ ⟨x, (ker_residue (R := E)).le x.2⟩, rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker (mapBaseChange ℤ E (ResidueField E))
  rw [LinearMap.range_eq_top.2 (mapBaseChange_surjective ℤ E _ hs), finrank_top, finrank_kaehlerDifferential_eq_of_isPBasis p _ b hb, ← hr,
    LinearMap.finrank_range_of_inj hinj] at h
  rw [← h, ← (IsRegularLocalRing.iff_finrank_cotangentSpace E).1 inferInstance, add_comm]
  norm_cast

theorem exists_linearMap_span_eq_of_map_add {G k : Type*} [AddCommGroup G] [AddCommGroup k] (F : Set G) (h0 : (0 : G) ∈ F) (hF : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F)
    (L : G → k) (hL : ∀ a ∈ F, ∀ b ∈ F, L (a + b) = L a + L b) :
    ∃ l : Submodule.span ℤ F →ₗ[ℤ] k, ∀ a (h : a ∈ F), l ⟨a, Submodule.subset_span h⟩ = L a := by
  have hx : ∀ x ∈ Submodule.span ℤ F, ∃ a ∈ F, ∃ b ∈ F, x = a - b := fun x hx => by
    rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x h => exact ⟨x, h, 0, h0, by simp⟩
    | zero => exact ⟨0, h0, 0, h0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      exact ⟨_, hF a ha a' ha', _, hF b hb b' hb', by abel⟩
    | neg x _ hx => obtain ⟨a, ha, b, hb, rfl⟩ := hx; exact ⟨b, hb, a, ha, by abel⟩
  choose a ha b hb e using hx
  have key : ∀ x h, ∀ a' ∈ F, ∀ b' ∈ F, x = a' - b' → L (a x h) - L (b x h) = L a' - L b' :=
    fun x h a' ha' b' hb' e' => by
      rw [sub_eq_sub_iff_add_eq_add, ← hL _ (ha x h) _ hb', ← hL _ ha' _ (hb x h),
        ← sub_eq_sub_iff_add_eq_add.1 ((e x h).symm.trans e')]
  have hL0 : L 0 = 0 := by simpa using hL 0 h0 0 h0
  refine ⟨(AddMonoidHom.mk' (fun x => L (a x.1 x.2) - L (b x.1 x.2)) fun x y => ?_).toIntLinearMap, fun c hc => ?_⟩
  · rw [key _ _ _ (hF _ (ha x.1 x.2) _ (ha y.1 y.2)) _ (hF _ (hb x.1 x.2) _ (hb y.1 y.2))
      (by rw [Submodule.coe_add, add_sub_add_comm, ← e, ← e]), hL _ (ha _ _) _ (ha _ _), hL _ (hb _ _) _ (hb _ _)]
    abel
  · exact (key c _ c hc 0 h0 (by simp)).trans (by rw [hL0, sub_zero])

variable {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem finrank_residueField_kaehler_eq_rank_add (T : ToricFPair p Q c S) (E : Type w) [CommRing E] [IsLocalRing E] [CharP (ResidueField E) p] (ψ : S →+* E)
    (hgen : ∀ e, ∃ a b, IsUnit (ψ b) ∧ e * ψ b = ψ a)
    (hlift : ∀ g : S →+* DualNumber (ResidueField E), g p = 0 →
      (∀ q : Q, ¬ IsUnit (ψ (T.χ (.ofAdd q))) → g (T.χ (.ofAdd q)) = 0) → (∀ s, IsUnit (ψ s) → IsUnit (g s)) →
      ∃ g' : E →+* DualNumber (ResidueField E), g'.comp ψ = g)
    (h0 : ∀ q : Q, ¬ IsUnit (ψ (T.χ (.ofAdd q))) → ψ (T.χ (.ofAdd q)) = 0) (F : Set (Fin r → ℤ)) (hFQ : F ⊆ Q)
    (hF : ∀ q : Q, (q : Fin r → ℤ) ∈ F ↔ IsUnit (ψ (T.χ (.ofAdd q)))) :
    Module.Finite (ResidueField E) (ResidueField E ⊗[E] Ω[E⁄ℤ]) ∧
      finrank (ResidueField E) (ResidueField E ⊗[E] Ω[E⁄ℤ]) = finrank ℤ (Submodule.span ℤ F) + c := by
  classical
  set k := ResidueField E
  let σ : S →+* k := (residue E).comp ψ
  let x : Q → k := fun q => σ (T.χ (.ofAdd q))
  have hx : ∀ q : Q, (q : Fin r → ℤ) ∈ F ↔ x q ≠ 0 := fun q => (hF q).trans (residue_ne_zero_iff_isUnit _).symm
  have hxa : ∀ q q', x (q + q') = x q * x q' := fun q q' => by simp [x, ofAdd_add]
  let dd : E → k ⊗[E] Ω[E⁄ℤ] := fun e => 1 ⊗ₜ D ℤ E e
  have hdm : ∀ e e', dd (e * e') = residue E e • dd e' + residue E e' • dd e := fun e e' => by
    simp only [dd, Derivation.leibniz, tmul_add, tmul_smul, smul_tmul', Algebra.smul_def, smul_eq_mul]; rfl
  let W : Submodule k (Dual k (k ⊗[E] Ω[E⁄ℤ]) × ((Submodule.span ℤ F →ₗ[ℤ] k) × (Fin c → k))) :=
    { carrier := {w | (∀ (q : Q) (h : (q : Fin r → ℤ) ∈ F),
          w.1 (dd (ψ (T.χ (.ofAdd q)))) = w.2.1 ⟨q, Submodule.subset_span h⟩ * x q) ∧
        ∀ j, w.1 (dd (ψ (T.y j))) = w.2.2 j}
      add_mem' := fun h h' => ⟨fun q hq => by simp [h.1 q hq, h'.1 q hq, add_mul], fun j => by simp [h.2 j, h'.2 j]⟩
      zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
      smul_mem' := fun a _ h => ⟨fun q hq => by simp [h.1 q hq, mul_assoc], fun j => by simp [h.2 j]⟩ }
  have hF0 : (0 : Fin r → ℤ) ∈ F := (hF 0).2 (by simp)
  have hFa : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F := fun a ha b hb => (hx (⟨a, hFQ ha⟩ + ⟨b, hFQ hb⟩)).2 (by
    rw [hxa]; exact mul_ne_zero ((hx _).1 ha) ((hx _).1 hb))
  have b1 : Function.Bijective (LinearMap.fst k _ _ ∘ₗ W.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun l => ?_⟩
    · rintro ⟨⟨l, m, η⟩, h⟩ (rfl : l = 0)
      refine Subtype.ext (Prod.ext rfl (Prod.ext (LinearMap.ext fun ⟨y, hy⟩ => ?_) (funext fun j => (h.2 j).symm)))
      induction hy using Submodule.span_induction with
      | mem a ha => exact (mul_eq_zero.1 (h.1 ⟨a, hFQ ha⟩ ha).symm).resolve_right ((hx _).1 ha)
      | zero => exact map_zero m
      | add a b ha hb h1 h2 =>
        exact (map_add m ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [show m _ = 0 from h1, show m _ = 0 from h2, add_zero])
      | smul n a ha h1 => exact (map_smul m n ⟨a, ha⟩).trans (by rw [show m _ = 0 from h1, smul_zero])
    · obtain ⟨m, hm⟩ := exists_linearMap_span_eq_of_map_add F hF0 hFa
        (fun a => if h : a ∈ Q then l (dd (ψ (T.χ (.ofAdd ⟨a, h⟩)))) / x ⟨a, h⟩ else 0)
        fun a ha b hb => by
          have e := hdm (ψ (T.χ (.ofAdd ⟨a, hFQ ha⟩))) (ψ (T.χ (.ofAdd ⟨b, hFQ hb⟩)))
          rw [← map_mul, ← map_mul, ← ofAdd_add] at e
          have h1 := (hx ⟨a, hFQ ha⟩).1 ha
          have h2 := (hx ⟨b, hFQ hb⟩).1 hb
          rw [dif_pos (Q.add_mem (hFQ ha) (hFQ hb)), dif_pos (show a ∈ Q from hFQ ha),
            dif_pos (show b ∈ Q from hFQ hb)]
          refine (congrArg₂ (· / ·) (congrArg l e) (hxa ⟨a, hFQ ha⟩ ⟨b, hFQ hb⟩)).trans ?_
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          rw [div_add_div _ _ h1 h2, add_comm]
          exact congrArg (· / _) (congrArg (· + _) (mul_comm _ _))
      exact ⟨⟨⟨l, m, fun j => l (dd (ψ (T.y j)))⟩, fun q hq => by
        show _ = m _ * _
        rw [hm q hq, dif_pos q.2, div_mul_cancel₀ _ ((hx q).1 hq)], fun _ => rfl⟩, rfl⟩
  obtain ⟨φ, hc, -, hfe⟩ := FaceComplementIdeal.exists_toricPolynomialRing_hom_flat_formallyEtale T
  let _ := φ.toAlgebra
  have : Algebra.FormallyEtale (ToricPolynomialRing (ZMod p) Q c) (S ⧸ Ideal.span {((p : ℕ) : S)}) := hfe
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let π : DualNumber k →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  have hnil : IsNilpotent (RingHom.ker π) := ⟨2, by
    rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro u hu v hv
    have hu' : u.fst = 0 := hu
    have hv' : v.fst = 0 := hv
    exact TrivSqZeroExt.ext (by simp [hu']) (by simp [hu', hv'])⟩
  have hq : ∀ {C : Type w} [CommRing C] (g : S →+* C), g p = 0 → ∀ a ∈ Ideal.span {((p : ℕ) : S)}, g a = 0 :=
    fun g h a ha => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha; rw [map_mul, h, mul_zero]
  have hext : ∀ {C : Type w} [CommRing C] (f g : ToricPolynomialRing (ZMod p) Q c →+* C),
      (∀ q, f (toricMonomial _ Q c q) = g (toricMonomial _ Q c q)) → (∀ j, f (.X j) = g (.X j)) → f = g := fun f g h1 h2 =>
    MvPolynomial.ringHom_ext' (AddMonoidAlgebra.ringHom_ext' (RingHom.ext_zmod _ _)
      (MonoidHom.ext fun q => h1 q.toAdd)) h2
  have hpk : ∀ g : S →+* DualNumber k, g p = 0 := fun g => by
    rw [map_natCast, ← map_natCast (algebraMap k (DualNumber k)), CharP.cast_eq_zero, map_zero]
  have b2 : Function.Bijective (LinearMap.snd k _ _ ∘ₗ W.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun ⟨m, η⟩ => ?_⟩
    · rintro ⟨⟨l, m⟩, h⟩ (rfl : m = 0)
      let g₁ : S →+* DualNumber k :=
        { toFun s := ⟨σ s, l (dd (ψ s))⟩
          map_one' := TrivSqZeroExt.ext (map_one σ) (by simp [dd])
          map_mul' s t := TrivSqZeroExt.ext (map_mul σ s t) (by
            show l (dd (ψ (s * t))) = σ s * l (dd (ψ t)) + l (dd (ψ s)) * σ t
            rw [map_mul ψ, hdm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              mul_comm (l (dd (ψ s)))]; rfl)
          map_zero' := TrivSqZeroExt.ext (map_zero σ) (by simp [dd])
          map_add' s t := TrivSqZeroExt.ext (map_add σ s t) (by
            show l (dd (ψ (s + t))) = l (dd (ψ s)) + l (dd (ψ t))
            simp [dd, tmul_add]) }
      let g₂ : S →+* DualNumber k := (algebraMap k _).comp σ
      let G₁ := Ideal.Quotient.lift _ g₁ (hq g₁ (hpk g₁))
      let G₂ := Ideal.Quotient.lift _ g₂ (hq g₂ (hpk g₂))
      have e : G₁.comp φ = G₂.comp φ := hext _ _ (fun q => by
        rw [RingHom.comp_apply, RingHom.comp_apply, hc.1 q]
        refine TrivSqZeroExt.ext rfl ?_
        show l (dd (ψ _)) = 0
        by_cases hqF : (q : Fin r → ℤ) ∈ F
        · simpa using h.1 q hqF
        · simp [h0 q (mt (hF q).2 hqF), dd]) fun j => by
        rw [RingHom.comp_apply, RingHom.comp_apply, hc.2 j]
        exact TrivSqZeroExt.ext rfl (h.2 j)
      let _ := (G₂.comp φ).toAlgebra
      have e2 := Algebra.FormallyUnramified.lift_unique_of_ringHom (R := ToricPolynomialRing (ZMod p) Q c) π hnil
        { G₁ with commutes' := fun a => RingHom.congr_fun e a } { G₂ with commutes' := fun _ => rfl }
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))
      have e3 : ∀ s, l (dd (ψ s)) = 0 := fun s =>
        congrArg TrivSqZeroExt.snd (AlgHom.congr_fun e2 (Ideal.Quotient.mk _ s))
      have e4 : ∀ y, l (dd y) = 0 := fun y => by
        obtain ⟨a, b, hb, e⟩ := hgen y
        have := e3 a
        rw [← e, hdm, map_add, map_smul, map_smul, e3, smul_zero, zero_add, smul_eq_mul] at this
        exact (mul_eq_zero.1 this).resolve_left ((residue_ne_zero_iff_isUnit _).2 hb)
      refine Subtype.ext (Prod.ext (LinearMap.ext fun v => ?_) rfl)
      show l v = 0
      induction v with
      | add u v hu hv => rw [map_add, hu, hv, add_zero]
      | tmul a ω =>
        have hω : ω ∈ Submodule.span E (Set.range (D ℤ E)) := by rw [span_range_derivation]; trivial
        rw [show a ⊗ₜ[E] ω = a • (1 : k) ⊗ₜ[E] ω by rw [smul_tmul', smul_eq_mul, mul_one], map_smul]
        refine smul_eq_zero_of_right _ ?_
        induction hω using Submodule.span_induction with
        | mem _ h => obtain ⟨y, rfl⟩ := h; exact e4 y
        | zero => simp
        | add u v _ _ hu hv => rw [tmul_add, map_add, hu, hv, add_zero]
        | smul y u _ hu => rw [tmul_smul, ← algebraMap_smul k y, map_smul, hu, smul_zero]
    · let L : Q → k := fun q => if h : (q : Fin r → ℤ) ∈ F then m ⟨q, Submodule.subset_span h⟩ else 0
      have hL : ∀ (q : Q) h, L q = m ⟨q, Submodule.subset_span h⟩ := fun q h => dif_pos h
      let μ : Multiplicative Q →* DualNumber k :=
        { toFun q := ⟨x q.toAdd, L q.toAdd * x q.toAdd⟩
          map_one' := TrivSqZeroExt.ext (by simp [x]) (by
            show L 0 * _ = 0
            rw [show L 0 = 0 from (dif_pos hF0).trans (map_zero m), zero_mul])
          map_mul' q q' := TrivSqZeroExt.ext (hxa _ _) (by
            show L (q.toAdd + q'.toAdd) * x (q.toAdd + q'.toAdd) =
              x q.toAdd * (L q'.toAdd * x q'.toAdd) + L q.toAdd * x q.toAdd * x q'.toAdd
            rw [hxa]
            by_cases h1 : x q.toAdd = 0
            · simp [h1]
            by_cases h2 : x q'.toAdd = 0
            · simp [h2]
            have a1 := (hx _).2 h1
            have a2 := (hx _).2 h2
            rw [show L (q.toAdd + q'.toAdd) = L q.toAdd + L q'.toAdd by
              rw [hL _ a1, hL _ a2, hL _ (hFa _ a1 _ a2), ← map_add m]; rfl]
            ring) }
      let θ : ToricPolynomialRing (ZMod p) Q c →+* DualNumber k :=
        MvPolynomial.eval₂Hom (AddMonoidAlgebra.lift (ZMod p) (DualNumber k) Q μ).toRingHom
          fun j => ⟨σ (T.y j), η j⟩
      have hθ : ∀ q, θ (toricMonomial _ Q c q) = ⟨x q, L q * x q⟩ := fun q =>
        (MvPolynomial.eval₂Hom_C _ _ _).trans ((AddMonoidAlgebra.lift_single μ q 1).trans (one_smul _ _))
      have hθX : ∀ j, θ (.X j) = ⟨σ (T.y j), η j⟩ := fun j => MvPolynomial.eval₂Hom_X' _ _ j
      let σ' := Ideal.Quotient.lift _ σ (hq σ (by rw [map_natCast, CharP.cast_eq_zero]))
      have e : π.comp θ = σ'.comp φ :=
        hext _ _ (fun q => by rw [RingHom.comp_apply, RingHom.comp_apply, hθ, hc.1 q]; rfl)
          fun j => by rw [RingHom.comp_apply, RingHom.comp_apply, hc.2 j, hθX]; rfl
      let _ := θ.toAlgebra
      let _ : Algebra (ToricPolynomialRing (ZMod p) Q c) k := (π.comp θ).toAlgebra
      let π' : DualNumber k →ₐ[ToricPolynomialRing (ZMod p) Q c] k := { π with commutes' := fun _ => rfl }
      let G := Algebra.FormallySmooth.liftOfSurjective (R := ToricPolynomialRing (ZMod p) Q c)
        { σ' with commutes' := fun a => (RingHom.congr_fun e a).symm } π' (fun a => ⟨⟨a, 0⟩, rfl⟩) hnil
      have hG : ∀ s, (G (Ideal.Quotient.mk _ s)).fst = σ s := fun s =>
        Algebra.FormallySmooth.liftOfSurjective_apply _ π' _ hnil _
      have hGθ : ∀ a, G (φ a) = θ a := G.commutes
      obtain ⟨g', hg'⟩ := hlift (G.toRingHom.comp (Ideal.Quotient.mk _)) (hpk _) (fun q h => by
        show G (Ideal.Quotient.mk _ _) = 0
        rw [← hc.1 q, hGθ, hθ, not_not.1 (mt (hx q).2 (mt (hF q).1 h)), mul_zero]; rfl)
        fun s hs => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
          rw [show ((G.toRingHom.comp (Ideal.Quotient.mk _)) s).fst = σ s from hG s]
          exact hs.map (residue E))
      have h1 : ∀ s, g' (ψ s) = G (Ideal.Quotient.mk _ s) := RingHom.congr_fun hg'
      have h2 : ∀ y, (g' y).fst = residue E y := fun y => by
        obtain ⟨a, b, hb, e⟩ := hgen y
        refine mul_right_cancel₀ ((residue_ne_zero_iff_isUnit _).2 hb) ?_
        rw [← map_mul, e, show residue E (ψ b) = (g' (ψ b)).fst from (hG b).symm.trans (congrArg _ (h1 b).symm),
          ← TrivSqZeroExt.fst_mul, ← map_mul, e, h1, hG]; rfl
      let δ : Derivation ℤ E k :=
        Derivation.mk' (AddMonoidHom.mk' (fun y => (g' y).snd) fun a b => by simp).toIntLinearMap
          fun a b => by
            show (g' (a * b)).snd = residue E a * (g' b).snd + residue E b * (g' a).snd
            rw [map_mul, DualNumber.snd_mul, h2, h2, mul_comm (g' a).snd]
      have h3 : ∀ s, δ.liftKaehlerDifferential.liftBaseChange k (dd (ψ s)) = (G (Ideal.Quotient.mk _ s)).snd :=
        fun s => by
          rw [← h1]; simp [dd, δ]
      refine ⟨⟨⟨δ.liftKaehlerDifferential.liftBaseChange k, m, η⟩, fun q hq => ?_, fun j => ?_⟩, rfl⟩
      · show _ = m _ * _
        rw [h3, ← hc.1 q, hGθ, hθ]
        exact congrArg (· * x q) (dif_pos hq)
      · show _ = η j
        rw [h3, ← hc.2 j, hGθ, hθX]; rfl
  let e := (LinearEquiv.ofBijective _ b1).symm.trans (LinearEquiv.ofBijective _ b2)
  have hfin : Module.Finite k (Dual k (k ⊗[E] Ω[E⁄ℤ])) := Module.Finite.equiv e.symm
  refine ⟨(Module.finite_dual_iff k).1 hfin, ?_⟩
  rw [← Subspace.dual_finrank_eq, e.finrank_eq, finrank_prod, finrank_linearMap, finrank_self, mul_one,
    finrank_fin_fun]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.DifferentialRankCount
