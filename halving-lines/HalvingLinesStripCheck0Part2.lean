module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk16 : stripCertificateChunkCheck30 0 stripCertificate0 4096 = true := by
  decide +kernel

theorem stripCertificate0_chunk17 : stripCertificateChunkCheck30 0 stripCertificate0 4352 = true := by
  decide +kernel

theorem stripCertificate0_chunk18 : stripCertificateChunkCheck30 0 stripCertificate0 4608 = true := by
  decide +kernel

theorem stripCertificate0_chunk19 : stripCertificateChunkCheck30 0 stripCertificate0 4864 = true := by
  decide +kernel

theorem stripCertificate0_chunk20 : stripCertificateChunkCheck30 0 stripCertificate0 5120 = true := by
  decide +kernel

theorem stripCertificate0_chunk21 : stripCertificateChunkCheck30 0 stripCertificate0 5376 = true := by
  decide +kernel

theorem stripCertificate0_chunk22 : stripCertificateChunkCheck30 0 stripCertificate0 5632 = true := by
  decide +kernel

theorem stripCertificate0_chunk23 : stripCertificateChunkCheck30 0 stripCertificate0 5888 = true := by
  decide +kernel

end HalvingLines
