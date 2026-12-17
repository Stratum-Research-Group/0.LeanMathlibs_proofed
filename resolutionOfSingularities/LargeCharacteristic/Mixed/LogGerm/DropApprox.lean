import LargeCharacteristic.Mixed.LogDescent.Defs

noncomputable section

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem dropApprox_mem_of_mul_mem {B : Type*} [CommRing B] {V : Ideal B} (hV : V.IsMaximal)
    {𝔞 : Ideal B} {c : ℕ} (hc : V ^ c ≤ 𝔞) {t b : B} (ht : t ∉ V) (hb : t * b ∈ 𝔞) : b ∈ 𝔞 := by
  have h1 : Ideal.span {t} ⊔ V = ⊤ := by
    refine hV.1.2 _ (lt_of_le_of_ne le_sup_right fun h => ht ?_)
    rw [h]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self t)
  have h2 : Ideal.span {t} ⊔ V ^ c = ⊤ := Ideal.sup_pow_eq_top h1
  have h3 : (1 : B) ∈ Ideal.span {t} ⊔ V ^ c := h2 ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h3
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have : b = r * (t * b) + z * b := by
    calc b = (r * t + z) * b := by rw [hyz, one_mul]
      _ = r * (t * b) + z * b := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ (hc hz))

theorem dropApprox_comap_map {B : Type*} [CommRing B] (V : Ideal B) [hV : V.IsMaximal]
    [IsNoetherianRing (Localization.AtPrime V)] (𝔞 : Ideal B) {c : ℕ} (hc : V ^ c ≤ 𝔞) :
    (𝔞.map ((algebraMap (Localization.AtPrime V) (logCompletion (Localization.AtPrime V))).comp
      (algebraMap B (Localization.AtPrime V)))).comap
        ((algebraMap (Localization.AtPrime V) (logCompletion (Localization.AtPrime V))).comp
          (algebraMap B (Localization.AtPrime V))) = 𝔞 := by
  set L := Localization.AtPrime V
  refine le_antisymm (fun b hb => ?_) Ideal.le_comap_map
  rw [Ideal.mem_comap, ← Ideal.map_map] at hb
  set ev := (AdicCompletion.evalₐ (maximalIdeal L) c).toRingHom
  have hcomp : ev.comp (algebraMap L (logCompletion L)) = Ideal.Quotient.mk (maximalIdeal L ^ c) := by
    refine RingHom.ext fun ℓ => ?_
    show AdicCompletion.evalₐ (maximalIdeal L) c (algebraMap L (logCompletion L) ℓ) = _
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.evalₐ_of]
  have hev' : (ev.comp (algebraMap L (logCompletion L))) (algebraMap B L b) ∈
      (𝔞.map (algebraMap B L)).map (ev.comp (algebraMap L (logCompletion L))) := by
    rw [← Ideal.map_map]
    exact Ideal.mem_map_of_mem ev hb
  rw [hcomp] at hev'
  rw [Ideal.mem_quotient_iff_mem_sup] at hev'
  have hmL : maximalIdeal L ^ c ≤ 𝔞.map (algebraMap B L) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.map_mono hc
  rw [sup_eq_left.2 hmL] at hev'
  obtain ⟨⟨a', t⟩, hat⟩ := (IsLocalization.mem_map_algebraMap_iff V.primeCompl L).1 hev'
  simp only at hat
  rw [← map_mul, IsLocalization.eq_iff_exists V.primeCompl] at hat
  obtain ⟨t', ht'⟩ := hat
  have hmem : ((t' : B) * t) * b ∈ 𝔞 := by
    have : (t' : B) * (b * t) = t' * a' := ht'
    rw [show ((t' : B) * t) * b = t' * (b * t) by ring, this]
    exact Ideal.mul_mem_left _ _ a'.2
  refine dropApprox_mem_of_mul_mem hV hc ?_ hmem
  exact (V.primeCompl.mul_mem t'.2 t.2)

theorem dropApprox_exists_sub_mem {B : Type*} [CommRing B] (V : Ideal B) [hV : V.IsMaximal]
    [IsNoetherianRing (Localization.AtPrime V)] (z : logCompletion (Localization.AtPrime V))
    (c : ℕ) : ∃ b : B, z - algebraMap _ (logCompletion (Localization.AtPrime V))
      (algebraMap B (Localization.AtPrime V) b) ∈
        maximalIdeal (logCompletion (Localization.AtPrime V)) ^ c := by
  set L := Localization.AtPrime V
  obtain ⟨ℓ, hℓ⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal L) L c z)
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.mk'_surjective V.primeCompl ℓ
  have hfg : (maximalIdeal L).FG := IsNoetherian.noetherian _

  have h1 : z - algebraMap L (logCompletion L) ℓ ∈ maximalIdeal (logCompletion L) ^ c := by
    have hk' : z - algebraMap L (logCompletion L) ℓ ∈
        (AdicCompletion.eval (maximalIdeal L) L c).ker := by
      rw [LinearMap.mem_ker, map_sub, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, AdicCompletion.eval_of, Submodule.mkQ_apply, hℓ, sub_self]
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval hfg] at hk'
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    refine Submodule.smul_induction_on hk' (fun r hr y _ => ?_) (fun _ _ h1 h2 => Ideal.add_mem _ h1 h2)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)

  have h2 : ∃ t'' : B, ℓ - algebraMap B L (b * t'') ∈ maximalIdeal L ^ c := by
    have h1' : Ideal.span {(t : B)} ⊔ V = ⊤ := by
      refine hV.1.2 _ (lt_of_le_of_ne le_sup_right fun h => t.2 ?_)
      have ht : (t : B) ∈ Ideal.span {(t : B)} ⊔ V :=
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      rwa [← h] at ht
    have h3 : (1 : B) ∈ Ideal.span {(t : B)} ⊔ V ^ c := (Ideal.sup_pow_eq_top h1') ▸ Submodule.mem_top
    obtain ⟨y, hy, v, hv, hyv⟩ := Submodule.mem_sup.1 h3
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    refine ⟨r, ?_⟩
    have hv' : algebraMap B L v ∈ maximalIdeal L ^ c := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hv
    have heq : ℓ - algebraMap B L (b * r) = ℓ * algebraMap B L v := by
      have ht : ℓ * algebraMap B L t = algebraMap B L b := by
        rw [← hbt, IsLocalization.mk'_spec]
      have : algebraMap B L v = 1 - algebraMap B L (r * t) := by
        rw [← map_one (algebraMap B L), ← map_sub, ← hyv]; ring_nf
      rw [this, map_mul, map_mul, ← ht]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ hv'
  obtain ⟨t'', ht''⟩ := h2
  refine ⟨b * t'', ?_⟩
  have : z - algebraMap L (logCompletion L) (algebraMap B L (b * t'')) =
      (z - algebraMap L (logCompletion L) ℓ) +
        algebraMap L (logCompletion L) (ℓ - algebraMap B L (b * t'')) := by
    rw [map_sub]; ring
  rw [this]
  refine Ideal.add_mem _ h1 ?_
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ht''

end LargeCharacteristic.Mixed

end
