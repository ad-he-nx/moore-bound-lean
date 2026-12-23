module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk8 : stripCertificateChunkCheck30 0 stripCertificate0 2048 = true := by
  decide +kernel

theorem stripCertificate0_chunk9 : stripCertificateChunkCheck30 0 stripCertificate0 2304 = true := by
  decide +kernel

theorem stripCertificate0_chunk10 : stripCertificateChunkCheck30 0 stripCertificate0 2560 = true := by
  decide +kernel

theorem stripCertificate0_chunk11 : stripCertificateChunkCheck30 0 stripCertificate0 2816 = true := by
  decide +kernel

theorem stripCertificate0_chunk12 : stripCertificateChunkCheck30 0 stripCertificate0 3072 = true := by
  decide +kernel

theorem stripCertificate0_chunk13 : stripCertificateChunkCheck30 0 stripCertificate0 3328 = true := by
  decide +kernel

theorem stripCertificate0_chunk14 : stripCertificateChunkCheck30 0 stripCertificate0 3584 = true := by
  decide +kernel

theorem stripCertificate0_chunk15 : stripCertificateChunkCheck30 0 stripCertificate0 3840 = true := by
  decide +kernel

end HalvingLines
