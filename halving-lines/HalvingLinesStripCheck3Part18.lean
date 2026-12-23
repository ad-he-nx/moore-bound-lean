module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk144 : stripCertificateChunkCheck30 3 stripCertificate3 36864 = true := by
  decide +kernel

theorem stripCertificate3_chunk145 : stripCertificateChunkCheck30 3 stripCertificate3 37120 = true := by
  decide +kernel

theorem stripCertificate3_chunk146 : stripCertificateChunkCheck30 3 stripCertificate3 37376 = true := by
  decide +kernel

theorem stripCertificate3_chunk147 : stripCertificateChunkCheck30 3 stripCertificate3 37632 = true := by
  decide +kernel

theorem stripCertificate3_chunk148 : stripCertificateChunkCheck30 3 stripCertificate3 37888 = true := by
  decide +kernel

theorem stripCertificate3_chunk149 : stripCertificateChunkCheck30 3 stripCertificate3 38144 = true := by
  decide +kernel

theorem stripCertificate3_chunk150 : stripCertificateChunkCheck30 3 stripCertificate3 38400 = true := by
  decide +kernel

theorem stripCertificate3_chunk151 : stripCertificateChunkCheck30 3 stripCertificate3 38656 = true := by
  decide +kernel

end HalvingLines
