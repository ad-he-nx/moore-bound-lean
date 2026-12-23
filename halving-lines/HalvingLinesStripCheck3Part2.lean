module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk16 : stripCertificateChunkCheck30 3 stripCertificate3 4096 = true := by
  decide +kernel

theorem stripCertificate3_chunk17 : stripCertificateChunkCheck30 3 stripCertificate3 4352 = true := by
  decide +kernel

theorem stripCertificate3_chunk18 : stripCertificateChunkCheck30 3 stripCertificate3 4608 = true := by
  decide +kernel

theorem stripCertificate3_chunk19 : stripCertificateChunkCheck30 3 stripCertificate3 4864 = true := by
  decide +kernel

theorem stripCertificate3_chunk20 : stripCertificateChunkCheck30 3 stripCertificate3 5120 = true := by
  decide +kernel

theorem stripCertificate3_chunk21 : stripCertificateChunkCheck30 3 stripCertificate3 5376 = true := by
  decide +kernel

theorem stripCertificate3_chunk22 : stripCertificateChunkCheck30 3 stripCertificate3 5632 = true := by
  decide +kernel

theorem stripCertificate3_chunk23 : stripCertificateChunkCheck30 3 stripCertificate3 5888 = true := by
  decide +kernel

end HalvingLines
